#!/usr/bin/env python3
"""Sequential single-threaded 5-checker Lean 4.33.1 verification runner for W3 Effective Irrationality.

Portable runner with zero machine-specific hardcoded paths:
  - Imports local `verify_p1_lean5_fixed.py` relative to `Path(__file__).resolve().parent`.
  - Reads `.lean` sources from `<WORKDIR>/lean` and writes `.oleans` / JSON receipts to
    `<WORKDIR>/oleans` and `<WORKDIR>/receipts` (default: directory of this script, override
    via `W3_WORKDIR`).
  - Toolchain and external checker directories default to standard `elan` / `PATH` locations
    and can be overridden via environment variables:
      `LEAN_V4331_SYSROOT`, `LEAN_V4360_BIN`, `LEAN4EXPORT_BIN`, `MATHLIB_PROJECT_DIR`,
      and optional `LEAN_LOCK_WRAPPER` (for serialized execution via a mutex wrapper).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from verify_p1_lean5_fixed import (  # noqa: E402
    PERMITTED_AXIOMS,
    parse_print_axioms,
    static_source_audit,
)

EXE_SUFFIX = ".exe" if os.name == "nt" else ""
WORKDIR = Path(os.environ.get("W3_WORKDIR", str(SCRIPT_DIR))).resolve()
SRC_DIR = WORKDIR / "lean"
OLEANS_DIR = WORKDIR / "oleans"
RECEIPTS_DIR = WORKDIR / "receipts"

_ELAN_HOME = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
V4331_TC = Path(
    os.environ.get(
        "LEAN_V4331_SYSROOT",
        str(_ELAN_HOME / "toolchains" / "leanprover--lean4---v4.33.1"),
    )
)
V4331_BIN = V4331_TC / "bin"
V4360_BIN = Path(
    os.environ.get(
        "LEAN_V4360_BIN",
        str(_ELAN_HOME / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"),
    )
)
_LOCK_ENV = os.environ.get("LEAN_LOCK_WRAPPER", "").strip()
LOCK_WRAPPER: Path | None = Path(_LOCK_ENV) if _LOCK_ENV else None


def resolve_tool(preferred_dir: Path, name: str, env_override: str | None = None) -> str:
    if env_override:
        override = os.environ.get(env_override, "").strip()
        if override:
            return override
    candidate = preferred_dir / f"{name}{EXE_SUFFIX}"
    if candidate.exists():
        return str(candidate)
    found = shutil.which(name)
    return found if found else str(candidate)


def discover_mathlib_paths() -> list[Path]:
    paths: list[Path] = []
    proj_env = os.environ.get("MATHLIB_PROJECT_DIR", "").strip()
    if proj_env:
        proj = Path(proj_env)
        proj_lib = proj / ".lake" / "build" / "lib" / "lean"
        if proj_lib.exists():
            paths.append(proj_lib)
        pkgs_dir = proj / ".lake" / "packages"
        if pkgs_dir.exists():
            for d in sorted(pkgs_dir.iterdir()):
                lib = d / ".lake" / "build" / "lib" / "lean"
                if d.is_dir() and lib.exists():
                    paths.append(lib)
    return paths


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def make_env() -> dict[str, str]:
    lean_paths = [OLEANS_DIR, SRC_DIR, *discover_mathlib_paths()]
    env = dict(os.environ)
    if V4331_TC.exists():
        env["LEAN_SYSROOT"] = str(V4331_TC)
    existing_lp = env.get("LEAN_PATH", "")
    parts = [str(p) for p in lean_paths if p.exists()]
    if existing_lp:
        parts.append(existing_lp)
    env["LEAN_PATH"] = os.pathsep.join(parts)
    if V4331_BIN.exists():
        env["PATH"] = str(V4331_BIN) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    env["RAYON_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    return env


def run_locked(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    out_path: Path,
    err_path: Path,
    timeout: int = 3600,
) -> tuple[int | str, float]:
    if LOCK_WRAPPER is not None and LOCK_WRAPPER.exists():
        full_cmd = [sys.executable, "-B", str(LOCK_WRAPPER), *cmd]
    else:
        full_cmd = list(cmd)
    env2 = dict(env)
    env2["LEAN_NUM_THREADS"] = "1"
    env2["RAYON_NUM_THREADS"] = "1"
    env2["OMP_NUM_THREADS"] = "1"
    rc: int | str = 1
    sec = 0.0
    for attempt in range(1, 5):
        t0 = time.monotonic()
        try:
            with out_path.open("wb") as so, err_path.open("wb") as se:
                proc = subprocess.run(
                    full_cmd, cwd=str(cwd), env=env2, stdout=so, stderr=se, timeout=timeout
                )
                rc = proc.returncode
        except subprocess.TimeoutExpired:
            rc = "timeout"
        sec = round(time.monotonic() - t0, 3)
        out_txt = out_path.read_text(encoding="utf-8", errors="replace") if out_path.exists() else ""
        err_txt = err_path.read_text(encoding="utf-8", errors="replace") if err_path.exists() else ""
        combined = out_txt + err_txt
        if rc != 0 and ("failed to read file" in combined or "memory allocation" in combined) and attempt < 4:
            print(f"  transient mmap/OOM failure (attempt {attempt}/4), retrying in 20s...", flush=True)
            time.sleep(20)
            continue
        return rc, sec
    return rc, sec


def has_warnings_or_errors(out_txt: str, err_txt: str) -> list[str]:
    issues = []
    for line in (out_txt + "\n" + err_txt).splitlines():
        if re.search(r":\d+:\d+:\s*(warning|error):", line):
            issues.append(line.strip())
    return issues


def extract_print_axiom_targets(src: Path) -> list[str]:
    targets = []
    for line in src.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^\s*#print\s+axioms\s+([^\s]+)", line)
        if m:
            targets.append(m.group(1))
    return targets


def compile_only(mod: str) -> int:
    OLEANS_DIR.mkdir(parents=True, exist_ok=True)
    work = RECEIPTS_DIR / f"_dev_{mod}"
    work.mkdir(parents=True, exist_ok=True)
    src = SRC_DIR / f"{mod}.lean"
    out_olean = OLEANS_DIR / f"{mod}.olean"
    env = make_env()
    lean_bin = resolve_tool(V4331_BIN, "lean")
    lo, le = work / "lean.out", work / "lean.err"
    rc, sec = run_locked(
        [lean_bin, "-j", "1", f"--root={SRC_DIR}", "-o", str(out_olean), str(src)],
        SRC_DIR,
        env,
        lo,
        le,
    )
    o = lo.read_text(encoding="utf-8", errors="replace")
    e = le.read_text(encoding="utf-8", errors="replace")
    print(f"[compile {mod}] exit={rc} ({sec}s)")
    if o.strip():
        print("--- STDOUT ---")
        print(o[:4000])
    if e.strip():
        print("--- STDERR ---")
        print(e[:4000])
    return 0 if rc == 0 else 1


def verify_module_5checker(mod: str) -> dict:
    OLEANS_DIR.mkdir(parents=True, exist_ok=True)
    RECEIPTS_DIR.mkdir(parents=True, exist_ok=True)
    work = RECEIPTS_DIR / mod
    work.mkdir(parents=True, exist_ok=True)
    src = SRC_DIR / f"{mod}.lean"
    out_olean = OLEANS_DIR / f"{mod}.olean"
    targets = extract_print_axiom_targets(src)
    audit = static_source_audit(src)
    print(f"\n=== [{mod}] Lean 4.33.1 | {len(targets)} targets | static_clean={audit['clean']} ===", flush=True)

    env = make_env()
    lean_bin = resolve_tool(V4331_BIN, "lean")
    leanchecker_bin = resolve_tool(V4331_BIN, "leanchecker")
    lean4export_bin = resolve_tool(V4331_BIN, "lean4export", env_override="LEAN4EXPORT_BIN")
    con_leche_bin = resolve_tool(V4360_BIN, "con-leche")
    con_ron_bin = resolve_tool(V4360_BIN, "con-ron")
    nanoda_bin = resolve_tool(V4360_BIN, "nanoda_bin")

    receipt: dict = {
        "module": mod,
        "toolchain": "4.33.1",
        "source_relpath": f"lean/{mod}.lean",
        "source_sha256": audit["source_sha256"],
        "exported_targets": targets,
        "permitted_axioms": PERMITTED_AXIOMS,
        "utc_start": datetime.now(timezone.utc).isoformat(),
        "static_audit": audit,
    }

    # 1. lean -j 1
    lo, le = work / "lean.out", work / "lean.err"
    rc1, sec1 = run_locked(
        [lean_bin, "-j", "1", f"--root={SRC_DIR}", "-o", str(out_olean), str(src)],
        SRC_DIR,
        env,
        lo,
        le,
    )
    out1 = lo.read_text(encoding="utf-8", errors="replace")
    err1 = le.read_text(encoding="utf-8", errors="replace")
    diag1 = has_warnings_or_errors(out1, err1)
    ax1 = parse_print_axioms(out1, expected_targets=targets)
    receipt["lean"] = {
        "exit": rc1,
        "sec": sec1,
        "warning_or_error_lines": diag1,
        "axiom_audit": ax1,
        "olean_sha256": sha256_file(out_olean) if out_olean.exists() else None,
        "olean_bytes": out_olean.stat().st_size if out_olean.exists() else 0,
        "stderr": err1[-1500:],
    }
    print(
        f"  1/5 lean: exit={rc1} ({sec1}s) diags={len(diag1)} "
        f"axioms={ax1['parsed_count']}/{ax1['expected_count']} clean={ax1['clean']}",
        flush=True,
    )
    if rc1 != 0:
        receipt["all_five_passed"] = False
        (RECEIPTS_DIR / f"{mod}_5CHECKER.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        return receipt

    # 2. leanchecker
    lco, lce = work / "leanchecker.out", work / "leanchecker.err"
    rc2, sec2 = run_locked([leanchecker_bin, mod], OLEANS_DIR, env, lco, lce)
    receipt["leanchecker"] = {
        "exit": rc2,
        "sec": sec2,
        "stdout": lco.read_text(encoding="utf-8", errors="replace")[-1000:],
        "stderr": lce.read_text(encoding="utf-8", errors="replace")[-1000:],
    }
    print(f"  2/5 leanchecker: exit={rc2} ({sec2}s)", flush=True)

    # 3. lean4export
    exp_file = work / f"{mod}.export"
    exp_err = work / "lean4export.err"
    rc3, sec3 = run_locked([lean4export_bin, mod, "--", *targets], OLEANS_DIR, env, exp_file, exp_err)
    exp_bytes = exp_file.stat().st_size if exp_file.exists() else 0
    exp_sha = sha256_file(exp_file) if (rc3 == 0 and exp_file.exists()) else None
    receipt["export"] = {
        "exit": rc3,
        "sec": sec3,
        "bytes": exp_bytes,
        "sha256": exp_sha,
        "stderr": exp_err.read_text(encoding="utf-8", errors="replace")[-1000:],
    }
    print(f"  3/5 lean4export: exit={rc3} ({sec3}s) bytes={exp_bytes:,}", flush=True)

    env4360 = dict(os.environ)
    if V4360_BIN.exists():
        env4360["PATH"] = str(V4360_BIN) + os.pathsep + env4360.get("PATH", "")

    cl_ok = cr_ok = nan_ok = False
    if rc3 == 0 and exp_file.exists():
        # 4. con-leche --verified
        clo, cle = work / "con_leche.out", work / "con_leche.err"
        rc4, sec4 = run_locked([con_leche_bin, "--verified", str(exp_file)], work, env4360, clo, cle)
        cl_o = clo.read_text(encoding="utf-8", errors="replace")
        cl_e = cle.read_text(encoding="utf-8", errors="replace")
        receipt["con_leche_verified"] = {"exit": rc4, "sec": sec4, "stdout": cl_o[-1000:], "stderr": cl_e[-1000:]}
        cl_ok = rc4 == 0
        print(f"  4/5 con-leche --verified: exit={rc4} ({sec4}s) {cl_o.strip()[:120]}", flush=True)

        # 5. con-ron --verified
        cro, cre = work / "con_ron.out", work / "con_ron.err"
        rc5, sec5 = run_locked([con_ron_bin, "--verified", str(exp_file)], work, env4360, cro, cre)
        cr_o = cro.read_text(encoding="utf-8", errors="replace")
        cr_e = cre.read_text(encoding="utf-8", errors="replace")
        receipt["con_ron_verified"] = {"exit": rc5, "sec": sec5, "stdout": cr_o[-1000:], "stderr": cr_e[-1000:]}
        cr_ok = rc5 == 0
        print(f"  5/5 con-ron --verified: exit={rc5} ({sec5}s) {cr_o.strip()[:120]}", flush=True)

        # 6. nanoda_bin
        nan_cfg = work / f"nanoda_{mod}.json"
        nan_cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp_file),
                    "permitted_axioms": PERMITTED_AXIOMS,
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "print_success_message": True,
                    "pp_to_stdout": False,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        no, ne = work / "nanoda.out", work / "nanoda.err"
        rc6, sec6 = run_locked([nanoda_bin, str(nan_cfg)], work, env4360, no, ne)
        nan_o = no.read_text(encoding="utf-8", errors="replace")
        nan_e = ne.read_text(encoding="utf-8", errors="replace")
        receipt["nanoda_bin"] = {"exit": rc6, "sec": sec6, "stdout": nan_o[-1000:], "stderr": nan_e[-1000:]}
        nan_ok = rc6 == 0
        print(f"  6/5 nanoda_bin: exit={rc6} ({sec6}s) {nan_o.strip()[:120]}", flush=True)

        if cl_ok and cr_ok and nan_ok and exp_file.exists():
            exp_file.unlink()

    all_ok = bool(
        audit["clean"]
        and rc1 == 0
        and len(diag1) == 0
        and ax1["clean"]
        and ax1["all_targets_accounted"]
        and rc2 == 0
        and rc3 == 0
        and cl_ok
        and cr_ok
        and nan_ok
    )
    receipt["all_five_passed"] = all_ok
    receipt["utc_end"] = datetime.now(timezone.utc).isoformat()
    (RECEIPTS_DIR / f"{mod}_5CHECKER.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"==> [{mod}] ALL_5_PASSED={all_ok}", flush=True)
    return receipt


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--compile", nargs="+", help="Dev compile modules only")
    ap.add_argument("--verify5", nargs="+", help="Run full 5-checker verification on modules")
    args = ap.parse_args()
    if args.compile:
        for mod in args.compile:
            rc = compile_only(mod)
            if rc != 0:
                sys.exit(rc)
    if args.verify5:
        results = [verify_module_5checker(mod) for mod in args.verify5]
        summary = {
            "toolchain": "4.33.1",
            "generated_utc": datetime.now(timezone.utc).isoformat(),
            "modules": [
                {
                    "module": r["module"],
                    "targets": len(r["exported_targets"]),
                    "all_five_passed": r["all_five_passed"],
                    "source_sha256": r["source_sha256"],
                    "export_bytes": r.get("export", {}).get("bytes"),
                    "export_sha256": r.get("export", {}).get("sha256"),
                }
                for r in results
            ],
            "total_targets": sum(len(r["exported_targets"]) for r in results),
            "all_passed": all(r["all_five_passed"] for r in results),
        }
        (RECEIPTS_DIR / "MASTER_5CHECKER_SUMMARY.json").write_text(
            json.dumps(summary, indent=2) + "\n", encoding="utf-8"
        )
        print(f"\n=== SUMMARY: all_passed={summary['all_passed']} ({summary['total_targets']} targets) ===")
        sys.exit(0 if summary["all_passed"] else 1)


if __name__ == "__main__":
    main()
