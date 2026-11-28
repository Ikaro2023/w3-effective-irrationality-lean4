"""Five-checker Lean 4.35.0 verification runner for Paper 1 upgrade modules (hardened parser).

Audit-closure upgrade of `D:\\master_upgrade_20261127\\work_p1\\verify_p1_lean5.py` addressing:
  - Target-completeness enforcement and fail-closed `#print axioms` parsing (`CROSS_AUDIT_CLAUDE_WAVE3B.md` P1-R1,
    `CROSS_AUDIT_CODEX_WAVE3A.md`, and Wave 3B audit findings T1-m2, T1-m3, T1-m4).
    Note: upstream `verify_p1_lean5.py` already used multiline `re.DOTALL` matching on regenerated receipts;
    the primary hardening added here is strict target-completeness enforcement, embedded-prime declaration
    name support (`foo'`), fail-closed `clean=None` on empty untargeted output, and folding `lean.exit` and
    empty `lean.err` into receipt reparse cleanliness.

Improvements over the original script:
  1. Robust multiline `#print axioms` parser (`parse_print_axioms`):
     - Normalizes CRLF/CR line endings.
     - Handles embedded prime characters (`'`) in declaration names (e.g., `foo'`) as well as guillemets (`«»`)
       and arbitrary line wrapping anywhere in Lean's pretty-printer output.
     - Enforces target completeness when `expected_targets` is provided:
       computes `parsed_count`, `expected_count`, `missing_targets`, `extra_targets`,
       and `all_targets_accounted`. Sets `clean = (len(forbidden) == 0 and all_targets_accounted)`
       so an unparsed/missing target can NEVER silently produce `clean = True`.
     - Returns `clean = None` when `expected_targets is None` and stdout yields zero parsed declarations
       (e.g., compile-only runs without `#print axioms`).
  2. Read-only receipt reparsing mode (`--reparse-receipts <dir> --reparse-out <json>`):
     - Lightweight pure-Python audit over existing `lean.out`, `lean.err`, and `*_VERIFICATION.json`
       receipts without invoking `lean.exe` or modifying any input receipt; folds `lean.exit == 0` and
       empty `lean.err` into `all_modules_clean`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(r"C:\Users\OFFICE3\.gemini\antigravity\scratch\quantum_lean_breakthrough_20261125")
ELAN_HOME = ROOT / ".elan"
TOOLCHAIN = ELAN_HOME / "toolchains" / "leanprover--lean4---v4.35.0"
BIN = TOOLCHAIN / "bin"
REPO = ROOT / "work_repo"
BASELIB = REPO / ".lake" / "build" / "lib" / "lean"

WORK_P1 = Path(r"D:\master_upgrade_20261127\work_p1")
LEAN_P1 = WORK_P1 / "lean_p1"
RECEIPTS_DIR = WORK_P1 / "receipts"

PERMITTED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"@\[extern\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bsorryAx\b",
]

# Allow embedded primes (e.g. `foo'`) inside Lean declaration names by anchoring at line start.
_AXIOMS_LIST_RE = re.compile(
    r"(?m)^\s*'([^\r\n]+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
_NO_AXIOMS_RE = re.compile(
    r"(?m)^\s*'([^\r\n]+)'\s+does\s+not\s+depend\s+on\s+any\s+axioms\b",
    re.DOTALL,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    """Remove Lean line comments (-- ...) and nested block comments (/- ... -/)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def static_source_audit(lean_file: Path) -> dict:
    raw = lean_file.read_text(encoding="utf-8")
    stripped = strip_lean_comments(raw)
    hits = {}
    for pat in FORBIDDEN_PATTERNS:
        found = re.findall(pat, stripped)
        if found:
            hits[pat] = found
    return {
        "source_lines": len(raw.splitlines()),
        "source_bytes": lean_file.stat().st_size,
        "source_sha256": sha256_file(lean_file),
        "forbidden_hits": hits,
        "clean": len(hits) == 0,
    }


def parse_print_axioms(
    stdout: str,
    expected_targets: list[str] | None = None,
    permitted_axioms: list[str] | None = None,
) -> dict:
    """Parse Lean '#print axioms' output with full multiline wrapping support.

    Handles:
      - Single-line output: `'Foo.bar' depends on axioms: [propext, Classical.choice, Quot.sound]`
      - Wrapped bracket lists:
          `'Foo.bar' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]`
      - Line breaks before `depends on axioms:` or inside `does not depend on any axioms`
      - Zero-axiom declarations: `'Foo.bar' does not depend on any axioms`
      - CRLF / LF line endings

    When `expected_targets` is provided, `clean` is True iff every expected target
    was parsed AND every parsed axiom belongs to `permitted_axioms`.
    """
    allowed = list(PERMITTED_AXIOMS if permitted_axioms is None else permitted_axioms)
    allowed_set = set(allowed)
    text = stdout.replace("\r\n", "\n").replace("\r", "\n")

    entries: list[tuple[int, str, list[str], bool]] = []
    for m in _AXIOMS_LIST_RE.finditer(text):
        decl = m.group(1).strip()
        raw_body = m.group(2)
        wrapped = "\n" in m.group(0)
        axs = [re.sub(r"\s+", "", tok) for tok in raw_body.split(",") if tok.strip()]
        entries.append((m.start(), decl, axs, wrapped))

    for m2 in _NO_AXIOMS_RE.finditer(text):
        decl = m2.group(1).strip()
        wrapped = "\n" in m2.group(0)
        entries.append((m2.start(), decl, [], wrapped))

    entries.sort(key=lambda item: item[0])

    axioms_by_decl: dict[str, list[str]] = {}
    wrapped_decls: list[str] = []
    duplicate_decls: list[str] = []
    forbidden: list[dict[str, str]] = []

    for _, decl, axs, wrapped in entries:
        if decl in axioms_by_decl:
            duplicate_decls.append(decl)
        axioms_by_decl[decl] = axs
        if wrapped and decl not in wrapped_decls:
            wrapped_decls.append(decl)
        for a in axs:
            if a not in allowed_set:
                forbidden.append({"decl": decl, "axiom": a})

    if expected_targets is not None:
        missing_targets = [t for t in expected_targets if t not in axioms_by_decl]
        expected_set = set(expected_targets)
        extra_targets = [d for d in axioms_by_decl if d not in expected_set]
        all_targets_accounted = len(missing_targets) == 0
        expected_count: int | None = len(expected_targets)
        clean: bool | None = (
            len(forbidden) == 0
            and all_targets_accounted
            and len(axioms_by_decl) >= len(expected_targets)
        )
    else:
        missing_targets = []
        extra_targets = []
        all_targets_accounted = None
        expected_count = None
        clean = None if len(axioms_by_decl) == 0 else (len(forbidden) == 0)

    return {
        "axioms_by_decl": axioms_by_decl,
        "parsed_count": len(axioms_by_decl),
        "expected_count": expected_count,
        "missing_targets": missing_targets,
        "extra_targets": extra_targets,
        "wrapped_decls": wrapped_decls,
        "duplicate_decls": duplicate_decls,
        "all_targets_accounted": all_targets_accounted,
        "unpermitted_axioms": forbidden,
        "permitted_axioms": allowed,
        "clean": clean,
    }


def reparse_existing_receipts(receipts_dir: Path, out_path: Path | None = None) -> dict:
    """Read-only reparse of all existing Paper 1 receipt `lean.out` logs."""
    receipt_files = sorted(receipts_dir.glob("*_VERIFICATION.json"))
    if not receipt_files:
        raise FileNotFoundError(f"No *_VERIFICATION.json files found in {receipts_dir}")

    modules_report: dict[str, dict] = {}
    all_clean = True
    total_parsed = 0
    total_expected = 0

    for rf in receipt_files:
        rec = json.loads(rf.read_text(encoding="utf-8"))
        module = rec["module"]
        slug = module.replace(".", "_")
        expected_targets = list(rec.get("exported_targets", []))
        lean_out_path = receipts_dir / slug / "lean.out"
        lean_err_path = receipts_dir / slug / "lean.err"
        if not lean_out_path.exists():
            raise FileNotFoundError(f"Expected lean.out not found: {lean_out_path}")

        raw_stdout = lean_out_path.read_text(encoding="utf-8", errors="replace")
        raw_stderr = lean_err_path.read_text(encoding="utf-8", errors="replace") if lean_err_path.exists() else ""
        receipt_stdout = rec.get("lean", {}).get("stdout", "")
        receipt_stderr = rec.get("lean", {}).get("stderr", "")
        lean_exit = rec.get("lean", {}).get("exit")
        lean_exit_ok = lean_exit == 0
        lean_err_empty = (raw_stderr == "" and receipt_stderr == "")
        stdout_matches_receipt = (
            raw_stdout.replace("\r\n", "\n") == receipt_stdout.replace("\r\n", "\n")
        )
        parsed = parse_print_axioms(raw_stdout, expected_targets=expected_targets)

        old_single_line = {}
        for line in raw_stdout.splitlines():
            m = re.match(r"^'([^\r\n]+)' depends on axioms: \[([^\]]*)\]$", line.strip())
            if m:
                old_single_line[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]

        module_clean = bool(parsed["clean"]) and stdout_matches_receipt and lean_exit_ok and lean_err_empty
        modules_report[module] = {
            "receipt_json_path": str(rf),
            "receipt_json_sha256": sha256_file(rf),
            "lean_out_path": str(lean_out_path),
            "lean_out_sha256": sha256_file(lean_out_path),
            "lean_out_bytes": lean_out_path.stat().st_size,
            "lean_err_path": str(lean_err_path) if lean_err_path.exists() else None,
            "lean_err_bytes": lean_err_path.stat().st_size if lean_err_path.exists() else 0,
            "lean_err_empty": lean_err_empty,
            "lean_exit": lean_exit,
            "lean_exit_ok": lean_exit_ok,
            "stdout_matches_receipt": stdout_matches_receipt,
            "single_line_legacy_parsed_count": len(old_single_line),
            "single_line_legacy_missed_targets": [t for t in expected_targets if t not in old_single_line],
            "multiline_parsed_count": parsed["parsed_count"],
            "expected_target_count": parsed["expected_count"],
            "missing_targets": parsed["missing_targets"],
            "extra_targets": parsed["extra_targets"],
            "wrapped_decls": parsed["wrapped_decls"],
            "all_targets_accounted": parsed["all_targets_accounted"],
            "unpermitted_axioms": parsed["unpermitted_axioms"],
            "clean": module_clean,
            "axioms_by_decl": parsed["axioms_by_decl"],
        }
        all_clean = all_clean and module_clean
        total_parsed += parsed["parsed_count"]
        total_expected += len(expected_targets)

    report = {
        "schema": "p1_multiline_axioms_reparse_v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "receipts_dir": str(receipts_dir),
        "permitted_axioms": PERMITTED_AXIOMS,
        "summary": {
            "module_count": len(modules_report),
            "total_parsed_targets": total_parsed,
            "total_expected_targets": total_expected,
            "all_modules_clean": all_clean,
            "finite_sharp_lower_ratio": (
                f"{modules_report['P1Upgrade.FiniteSharpLower']['multiline_parsed_count']}/"
                f"{modules_report['P1Upgrade.FiniteSharpLower']['expected_target_count']}"
                if "P1Upgrade.FiniteSharpLower" in modules_report
                else None
            ),
            "submission_bridge_ratio": (
                f"{modules_report['P1Upgrade.SubmissionBridge']['multiline_parsed_count']}/"
                f"{modules_report['P1Upgrade.SubmissionBridge']['expected_target_count']}"
                if "P1Upgrade.SubmissionBridge" in modules_report
                else None
            ),
        },
        "modules": modules_report,
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    return report


def build_env() -> dict:
    packages = sorted((REPO / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    lean_paths = [
        LEAN_P1,
        BASELIB,
        *packages,
        REPO,
        TOOLCHAIN / "lib" / "lean",
    ]
    env = dict(os.environ)
    env["ELAN_HOME"] = str(ELAN_HOME)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in lean_paths)
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = str(BIN) + os.pathsep + env.get("PATH", "")
    return env


def run_step(cmd: list[str], cwd: Path, env: dict, out_path: Path, err_path: Path, timeout: int) -> tuple[int | str, float]:
    t0 = time.monotonic()
    try:
        with out_path.open("wb") as so, err_path.open("wb") as se:
            proc = subprocess.run(
                cmd,
                cwd=str(cwd),
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=so,
                stderr=se,
                timeout=timeout,
            )
            rc: int | str = proc.returncode
    except subprocess.TimeoutExpired:
        rc = "timeout"
    return rc, round(time.monotonic() - t0, 3)


def verify_module(
    module: str,
    decls: list[str],
    keep_export: bool = False,
    compile_only: bool = False,
    timeout: int = 3600,
    receipts_dir: Path = RECEIPTS_DIR,
) -> dict:
    env = build_env()
    rel = Path(*module.split("."))
    src_path = (LEAN_P1 / rel).with_suffix(".lean")
    olean_path = (LEAN_P1 / rel).with_suffix(".olean")
    if not src_path.exists():
        raise FileNotFoundError(f"Source file not found: {src_path}")

    slug = module.replace(".", "_")
    work = receipts_dir / slug
    work.mkdir(parents=True, exist_ok=True)

    receipt: dict = {
        "module": module,
        "source_path": str(src_path),
        "olean_path": str(olean_path),
        "exported_targets": decls,
        "permitted_axioms": PERMITTED_AXIOMS,
        "utc_start": datetime.now(timezone.utc).isoformat(),
        "lean_num_threads": 1,
        "tools": {
            t: {
                "path": str(BIN / f"{t}.exe"),
                "sha256": sha256_file(BIN / f"{t}.exe"),
            }
            for t in ("lean", "leanchecker", "leanexport", "con-leche", "con-ron", "nanoda_bin")
        },
    }

    audit = static_source_audit(src_path)
    receipt["static_audit"] = audit
    print(f"[{module}] static_audit clean={audit['clean']} lines={audit['source_lines']} sha256={audit['source_sha256'][:16]}...", flush=True)

    lean_out = work / "lean.out"
    lean_err = work / "lean.err"
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(1, 6):
        rc, sec = run_step(
            [str(BIN / "lean.exe"), "-j", "1", f"--root={LEAN_P1}", "-o", str(olean_path), str(src_path)],
            LEAN_P1,
            env,
            lean_out,
            lean_err,
            timeout,
        )
        out_txt = lean_out.read_text(encoding="utf-8", errors="replace")
        err_txt = lean_err.read_text(encoding="utf-8", errors="replace")
        if rc != 0 and "failed to read file" in (out_txt + err_txt) and attempt < 5:
            print(f"[{module}] transient mmap read failure on attempt {attempt}/5; waiting 15s...", flush=True)
            time.sleep(15)
            continue
        break

    axiom_audit = parse_print_axioms(out_txt, expected_targets=decls if decls else None)
    receipt["lean"] = {
        "exit": rc,
        "sec": sec,
        "stdout": out_txt,
        "stderr": err_txt,
        "axiom_audit": axiom_audit,
        "olean_sha256": sha256_file(olean_path) if olean_path.exists() else None,
        "olean_bytes": olean_path.stat().st_size if olean_path.exists() else 0,
    }
    print(
        f"[{module}] 1/5 lean.exe exit={rc} sec={sec}s "
        f"axioms_parsed={axiom_audit['parsed_count']}/{axiom_audit['expected_count']} "
        f"axioms_clean={axiom_audit['clean']}",
        flush=True,
    )
    if rc != 0:
        receipt["all_five_passed"] = False
        receipt["utc_end"] = datetime.now(timezone.utc).isoformat()
        (receipts_dir / f"{slug}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        return receipt

    if compile_only:
        receipt["compile_only"] = True
        receipt["utc_end"] = datetime.now(timezone.utc).isoformat()
        (receipts_dir / f"{slug}_VERIFICATION.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        return receipt

    lc_out = work / "leanchecker.out"
    lc_err = work / "leanchecker.err"
    for attempt in range(1, 6):
        rc2, sec2 = run_step(
            [str(BIN / "leanchecker.exe"), "--verbose", module],
            LEAN_P1,
            env,
            lc_out,
            lc_err,
            timeout,
        )
        lc_out_txt = lc_out.read_text(encoding="utf-8", errors="replace")
        lc_err_txt = lc_err.read_text(encoding="utf-8", errors="replace")
        if rc2 != 0 and "failed to read file" in (lc_out_txt + lc_err_txt) and attempt < 5:
            time.sleep(15)
            continue
        break
    receipt["leanchecker"] = {
        "exit": rc2,
        "sec": sec2,
        "stdout_lines": len(lc_out_txt.splitlines()),
        "stdout_tail": lc_out_txt[-1000:],
        "stderr": lc_err_txt[-2000:],
        "stdout_sha256": sha256_file(lc_out),
    }

    exp_path = work / f"{slug}.ndjson"
    exp_err = work / "leanexport.err"
    for attempt in range(1, 6):
        rc_exp, sec_exp = run_step(
            [str(BIN / "leanexport.exe"), module, "--", *decls],
            LEAN_P1,
            env,
            exp_path,
            exp_err,
            timeout,
        )
        exp_err_txt = exp_err.read_text(encoding="utf-8", errors="replace")
        if rc_exp != 0 and "failed to read file" in exp_err_txt and attempt < 5:
            time.sleep(15)
            continue
        break
    exp_rec: dict = {
        "exit": rc_exp,
        "sec": sec_exp,
        "path": str(exp_path),
        "bytes": exp_path.stat().st_size if exp_path.exists() else 0,
        "stderr": exp_err_txt[-2000:],
    }
    if rc_exp == 0 and exp_path.exists():
        exp_rec["sha256"] = sha256_file(exp_path)
        with exp_path.open("r", encoding="utf-8") as fh:
            first = fh.readline().strip()
            exp_rec["header"] = json.loads(first) if first else None
            exp_rec["lines"] = 1 + sum(1 for _ in fh)
    receipt["export"] = exp_rec

    cl_ok = cr_ok = nan_ok = False
    if rc_exp == 0:
        cl_out, cl_err = work / "con_leche.out", work / "con_leche.err"
        rc3, sec3 = run_step([str(BIN / "con-leche.exe"), "--verified", "--jobs=1", str(exp_path)], work, env, cl_out, cl_err, timeout)
        cl_out_txt = cl_out.read_text(encoding="utf-8", errors="replace")
        cl_err_txt = cl_err.read_text(encoding="utf-8", errors="replace")
        m_cl = re.search(r"con-leche: accepted (\d+) declarations \(--verified\)", cl_out_txt)
        receipt["con_leche_verified"] = {
            "exit": rc3,
            "sec": sec3,
            "accepted_declarations": int(m_cl.group(1)) if m_cl else None,
            "stdout": cl_out_txt[-1000:],
            "stderr": cl_err_txt[-1500:],
        }
        cl_ok = rc3 == 0 and bool(m_cl)

        cr_out, cr_err = work / "con_ron.out", work / "con_ron.err"
        rc4, sec4 = run_step([str(BIN / "con-ron.exe"), "--verified", "--jobs=1", str(exp_path)], work, env, cr_out, cr_err, timeout)
        cr_out_txt = cr_out.read_text(encoding="utf-8", errors="replace")
        cr_err_txt = cr_err.read_text(encoding="utf-8", errors="replace")
        m_cr = re.search(r"con-ron: accepted (\d+) declarations \(--verified\)", cr_out_txt)
        receipt["con_ron_verified"] = {
            "exit": rc4,
            "sec": sec4,
            "accepted_declarations": int(m_cr.group(1)) if m_cr else None,
            "stdout": cr_out_txt[-1000:],
            "stderr": cr_err_txt[-1500:],
        }
        cr_ok = rc4 == 0 and bool(m_cr)

        nan_cfg = work / "nanoda_config.json"
        nan_cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp_path),
                    "use_stdin": False,
                    "permitted_axioms": PERMITTED_AXIOMS,
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_declars": decls,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        nan_out, nan_err = work / "nanoda.out", work / "nanoda.err"
        rc5, sec5 = run_step([str(BIN / "nanoda_bin.exe"), str(nan_cfg)], work, env, nan_out, nan_err, timeout)
        nan_out_txt = nan_out.read_text(encoding="utf-8", errors="replace")
        nan_err_txt = nan_err.read_text(encoding="utf-8", errors="replace")
        m_nan = re.search(r"Checked (\d+) declarations with no(?: typechecker)? errors", nan_out_txt)
        axioms_seen = sorted({a.rstrip(".") for a in re.findall(r"^axiom ([^\s{:]+)", nan_out_txt, re.MULTILINE)})
        unpermitted_nan = [a for a in axioms_seen if a not in PERMITTED_AXIOMS]
        receipt["nanoda_bin"] = {
            "exit": rc5,
            "sec": sec5,
            "checked_declarations": int(m_nan.group(1)) if m_nan else None,
            "success_line": m_nan.group(0) if m_nan else None,
            "axioms_printed": axioms_seen,
            "unpermitted_axioms": unpermitted_nan,
            "stdout_sha256": sha256_file(nan_out),
            "stderr": nan_err_txt[-1500:],
        }
        nan_ok = rc5 == 0 and bool(m_nan) and len(unpermitted_nan) == 0

        if not keep_export and exp_path.exists():
            exp_path.unlink()

    receipt["all_five_passed"] = bool(
        audit["clean"]
        and rc == 0
        and axiom_audit["clean"]
        and axiom_audit["all_targets_accounted"]
        and rc2 == 0
        and rc_exp == 0
        and cl_ok
        and cr_ok
        and nan_ok
    )
    receipt["utc_end"] = datetime.now(timezone.utc).isoformat()
    out_json = receipts_dir / f"{slug}_VERIFICATION.json"
    out_json.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def _self_test() -> None:
    """Built-in unit tests for edge cases in multiline `#print axioms` parsing."""
    sample = (
        "'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\r\n"
        "'A.two_wrapped' depends on axioms: [propext,\r\n"
        " Classical.choice,\r\n"
        " Quot.sound]\r\n"
        "'A.three_broken_header'\r\n"
        "  depends on axioms:\r\n"
        "  [propext, Quot.sound]\r\n"
        "'A.four_empty' does not depend on any axioms\r\n"
        "'A.five_empty_wrap'\r\n"
        "  does not depend\r\n"
        "  on any axioms\r\n"
    )
    res = parse_print_axioms(
        sample,
        expected_targets=["A.one", "A.two_wrapped", "A.three_broken_header", "A.four_empty", "A.five_empty_wrap"],
    )
    assert res["clean"] is True
    assert res["parsed_count"] == 5 and res["expected_count"] == 5
    assert res["missing_targets"] == []
    assert res["axioms_by_decl"]["A.four_empty"] == []
    assert res["axioms_by_decl"]["A.five_empty_wrap"] == []
    assert "A.two_wrapped" in res["wrapped_decls"]

    # Missing target MUST fail clean!
    res_miss = parse_print_axioms(sample, expected_targets=["A.one", "A.missing_decl"])
    assert res_miss["clean"] is False
    assert res_miss["all_targets_accounted"] is False
    assert res_miss["missing_targets"] == ["A.missing_decl"]

    # Unpermitted axiom MUST fail clean even when wrapped!
    bad = "'B.bad' depends on axioms: [propext,\n sorryAx,\n Quot.sound]\n"
    res_bad = parse_print_axioms(bad, expected_targets=["B.bad"])
    assert res_bad["clean"] is False
    assert res_bad["unpermitted_axioms"] == [{"decl": "B.bad", "axiom": "sorryAx"}]

    # T1-m2: Declaration names with trailing/embedded primes (e.g. foo', A.bar'_baz) MUST be parsed!
    prime_bad = "'A.foo'' depends on axioms: [propext, sorryAx]\n'A.bar'_baz' does not depend on any axioms\n"
    res_prime_bad = parse_print_axioms(prime_bad, expected_targets=None)
    assert res_prime_bad["clean"] is False
    assert "A.foo'" in res_prime_bad["axioms_by_decl"]
    assert "A.bar'_baz" in res_prime_bad["axioms_by_decl"]
    assert res_prime_bad["unpermitted_axioms"] == [{"decl": "A.foo'", "axiom": "sorryAx"}]

    # T1-m3: Empty output with expected_targets=None MUST return clean=None (never True)!
    res_empty = parse_print_axioms("", expected_targets=None)
    assert res_empty["clean"] is None
    assert res_empty["parsed_count"] == 0


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--module")
    ap.add_argument("--decl", action="append", default=[])
    ap.add_argument("--keep-export", action="store_true")
    ap.add_argument("--compile-only", action="store_true")
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--reparse-receipts", type=Path, help="Read-only reparse of existing receipts directory")
    ap.add_argument("--reparse-out", type=Path, help="Output JSON path for --reparse-receipts")
    ap.add_argument("--self-test", action="store_true", help="Run built-in parser unit tests")
    args = ap.parse_args()

    if args.self_test:
        _self_test()
        print("verify_p1_lean5_fixed.py: self-test PASSED", flush=True)
        if not args.reparse_receipts and not args.module:
            sys.exit(0)

    if args.reparse_receipts is not None:
        rep = reparse_existing_receipts(args.reparse_receipts, args.reparse_out)
        print(json.dumps(rep["summary"], indent=2), flush=True)
        sys.exit(0 if rep["summary"]["all_modules_clean"] else 1)

    if not args.module:
        ap.error("--module is required unless --reparse-receipts or --self-test is used")
    if not args.compile_only and not args.decl:
        ap.error("--decl is required unless --compile-only is set")
    rec = verify_module(
        args.module,
        args.decl,
        keep_export=args.keep_export,
        compile_only=args.compile_only,
        timeout=args.timeout,
    )
    ok = rec.get("lean", {}).get("exit") == 0 if args.compile_only else rec.get("all_five_passed", False)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
