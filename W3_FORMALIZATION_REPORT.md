# $W_3$ Effective Irrationality — Lean 4.33.1 Formalization & 5-Checker Verification Report

**Author:** Robert Kadlec (Masaryk University, Brno, Czech Republic; `kadlecr@mail.muni.cz`; ORCID: `0009-0003-9245-8130`)  
**Target Constant:** Equianharmonic CM period quotient $W_3 = 2^{-4/3} B(1/3, 1/3) = \frac{\sqrt{3}}{2^{7/3}\pi}\Gamma(1/3)^3$ ($\mu_{\mathrm{eff}}(W_3) \le 4.9225204$) + companion explicit all-$q \ge 1$ Apéry $\zeta(3)$ bound ($|\zeta(3) - p/q| \ge 3.578983 \times 10^{-18}\, q^{-17.2393978922}$).  
**Toolchain:** Lean 4.33.1 (`LEAN_NUM_THREADS=1`, `RAYON_NUM_THREADS=1`, sequential single-threaded verification via `verify_w3.py`).  
**Date:** November 28, 2026  
**AI Provenance:** Purely AI-generated research directed and supervised by the author, by whom full scholarly responsibility for the integrity, accuracy, and publication of all reported results is assumed (all mathematical derivations, Lean 4 formalizations, verification scripts, audits, and manuscript prose were executed by AI systems). This report forms part of a broader research project investigating the respective competencies of humans and large language models.

---

## 1. Executive Summary & 5-Checker Verification Ledger

All **3 modules** and all **51 exported target theorems** passed **100% of static, compilation, axiom, and five verification checks across four checker codebases** (`lean -j 1` and `leanchecker` sharing the official Lean 4.33.1 kernel, plus the three external Rust export checkers `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`) with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, **0 compiler warnings**, and **only standard Lean axioms `{propext, Classical.choice, Quot.sound}`**.
*(Note on archival & logs: intermediate `.export` payloads were SHA-256 hashed and deleted after all three export checkers exited `0`; `W3PadicFrobenius` and `W3EffectiveTransfer` emit benign `ring_nf` tactic suggestions without errors/warnings, `nanoda_bin` reports zero typechecker errors alongside its standard `"Unable to print axioms"` pretty-printer notice while enforcing `unpermitted_axiom_hard_error = true`, and `con-leche`/`con-ron` note in-process modelling of one `Lean.Syntax` inductive block.)*

**Cross-Model Read-Only Audit Status:** Audited in [AUDIT_CODEX_W3_LEAN4.md](AUDIT_CODEX_W3_LEAN4.md) (verdict: **`PASS_WITH_CAVEATS`**, **zero blocking defects** across all 3 Lean modules, all 51/51 targets, and all 6 recomputed source/`.olean` SHA-256 digests). All prose, Table 1 rounding/definition, Apéry denominator-bridge, checker-wording, and bibliography caveats identified in that audit have been remediated in this report and in `paper/W3_effective_irrationality.tex`/`.pdf` without modifying any of the frozen `.lean` files.

| Module | Lines | Targets | Static Clean | `lean -j 1` (diags) | `leanchecker` | `lean4export` (bytes) | `con-leche --verified` | `con-ron --verified` | `nanoda_bin` (decls) | All 5 Passed |
|---|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---:|
| [W3EffectiveCore.lean](lean/W3EffectiveCore.lean) | 749 | 20 | `true` | `exit=0` (`0`, 16.2s) | `exit=0` (19.1s) | `289,107,602` | `exit=0` (44,264, 7.1s) | `exit=0` (44,264, 13.5s) | `exit=0` (46,150, 20.5s) | **PASS** |
| [W3PadicFrobenius.lean](lean/W3PadicFrobenius.lean) | 1,782 | 19 | `true` | `exit=0` (`0`, 21.8s) | `exit=0` (24.1s) | `86,463,291` | `exit=0` (17,817, 2.5s) | `exit=0` (17,817, 3.8s) | `exit=0` (18,934, 4.8s) | **PASS** |
| [W3EffectiveTransfer.lean](lean/W3EffectiveTransfer.lean) | 825 | 12 | `true` | `exit=0` (`0`, 26.0s) | `exit=0` (17.6s) | `276,806,017` | `exit=0` (42,688, 14.7s) | `exit=0` (42,688, 12.3s) | `exit=0` (44,547, 18.8s) | **PASS** |
| **Total** | **3,356** | **51** | **3/3** | **3/3 (`0` diags)** | **3/3** | — | **3/3** | **3/3** | **3/3** | **3/3 PASS** |

### Cryptographic SHA-256 Receipts

| Module | Source SHA-256 | `.olean` SHA-256 | Export SHA-256 | Receipt File |
|---|---|---|---|---|
| `W3EffectiveCore` | `08bc838df0aa5036e229300d0a81bb9df0a6a07885df8ac5b111a0a2a28ed7be` | `afa0f24f7bb8f4aa6af0c65b8b7bdc94d2a4f5dabd49f05c04ccfa89ee574c5a` | `6583325c43a55fe22a9f8b335bd40de10d3c318cca99047f303fa08cc4148478` | [W3EffectiveCore_5CHECKER.json](receipts/W3EffectiveCore_5CHECKER.json) |
| `W3PadicFrobenius` | `edaacaf59df6ff55a2630d8cae793ec2ea1d53752bee0ff543abb6910a5d6dbd` | `6b4bd84fd4fc45a1e6522dd0a8f373282588af404bc0976ef20748404058fdb0` | `90a4f647f290ac2c9878e2b7ac0ee292f971e57fd022675aab0f76f902b6cb6f` | [W3PadicFrobenius_5CHECKER.json](receipts/W3PadicFrobenius_5CHECKER.json) |
| `W3EffectiveTransfer` | `2890f60cf7536d06cb6c68ce2da062c7b101fcba32af3c285c9f07b0f41af5dd` | `742515f9cb210953e297f8691ad2d63498c1d17e17dfc8176a647057d721d019` | `6221b1b5300028a49bd3ef2c38b8834d28995cc8a3c0991b20d52c332aa1eb23` | [W3EffectiveTransfer_5CHECKER.json](receipts/W3EffectiveTransfer_5CHECKER.json) |

Master summary receipt: [MASTER_5CHECKER_SUMMARY.json](receipts/MASTER_5CHECKER_SUMMARY.json).

---

## 2. Complete Inventory of All 51 Exported Theorems & Exact Axiom Lists

Every exported target below was audited by Lean's `#print axioms` (parsed with multiline wrapping support via `verify_p1_lean5_fixed.py`) AND hard-checked by `nanoda_bin` (`unpermitted_axiom_hard_error = true`). All 51 declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.

### 2.1 `W3EffectiveCore` (20 exported targets)

1. `W3EffectiveCore.w3Rec_recurrence` — Exact recurrence `3(n+2) u_{n+2} = 3(6n+7) u_{n+1} - (3n+1) u_n` for all `n`.
2. `W3EffectiveCore.A_seq_recurrence` — Specialization to `A_seq`.
3. `W3EffectiveCore.B_seq_recurrence` — Specialization to `B_seq`.
4. `W3EffectiveCore.w3Rec_unique` — Uniqueness of solutions over `ℚ` determined by `(u_0, u_1)`.
5. `W3EffectiveCore.casorati_closed_form` — Exact closed-form Casorati determinant `A_n B_{n+1} - A_{n+1} B_n = (-2 ∏_{k<n} (3k+1)) / (3^n (n+1)!)` for all `n`.
6. `W3EffectiveCore.casorati_neg` — Strict negativity `casorati n < 0` for all `n`.
7. `W3EffectiveCore.casorati_ne_zero` — Nonvanishing `casorati n ≠ 0` for all `n`.
8. `W3EffectiveCore.base_antideriv_poly_identity` — Cleared polynomial identity in `ℚ[X]` for `w(1 - 2f/3) = (w x(x+3))'`.
9. `W3EffectiveCore.telescoper_poly_identity` — Cleared all-`n` degree-4 polynomial telescoper identity in `ℚ[X]`.
10. `W3EffectiveCore.w3_kernel_nonneg` — `0 ≤ x(1-x)/(1+x)` for `x ∈ [0, 1]`.
11. `W3EffectiveCore.w3_kernel_le_max` — `x(1-x)/(1+x) ≤ 3 - 2√2` for `x ∈ [0, 1]` (via `(x - (√2 - 1))^2 ≥ 0`).
12. `W3EffectiveCore.w3_kernel_max_attained` — Exact attainment at `x = √2 - 1`.
13. `W3EffectiveCore.w3BaseAntideriv_hasDerivAt` — Pointwise real `HasDerivAt` identity on `(0, ∞)` for `J_0 - J_1 = 2`.
14. `W3EffectiveCore.w3Antideriv_hasDerivAt` — Pointwise real `HasDerivAt` identity on `(0, 1)` for the all-`n` telescoper `(R_n F_n)'`.
15. `W3EffectiveCore.w3Integral_zero_sub_one` — Exact Lebesgue interval-integral identity `w3Integral 0 - w3Integral 1 = 2`.
16. `W3EffectiveCore.w3Integral_recurrence` — Exact all-`n` three-term recurrence for the Lebesgue interval integrals `w3Integral n`.
17. `W3EffectiveCore.w3Integral_eq_linear_form` — Exact all-`n` linear-form identity `w3Integral n = A_seq n * w3Integral 0 + B_seq n`.
18. `W3EffectiveCore.w3Integral_zero_eq_beta` — Exact change-of-variables + symmetry proof `w3Integral 0 = 2^{-4/3} ∫₀¹ t^{-2/3}(1-t)^{-2/3} dt` (`= 2^{-4/3} B(1/3, 1/3)`).
19. `W3EffectiveCore.w3Integral_pos` — Strict positivity `0 < w3Integral n` for all `n`.
20. `W3EffectiveCore.w3Integral_le_exp_decay` — Exponential decay `w3Integral n ≤ w3Integral 0 * exp(-log(3 + 2√2) * n)` for all `n`.

### 2.2 `W3PadicFrobenius` (19 exported targets)

1. `W3PadicFrobenius.u_series_recurrence` — Exact ODE-derived recurrence for `u_series s n = [z^n](1 - 6z + z^2)^s`.
2. `W3PadicFrobenius.a_gf_eq_A_seq` — Exact generating-function identification `a_gf n = A_seq n` for all `n`.
3. `W3PadicFrobenius.b_conv_eq_B_seq` — Exact generating-function convolution `B_seq n = -2 ∑_{j=1}^n a_{n-j} c_{j-1} / j` for all `n`.
4. `W3PadicFrobenius.legendre_factorial_le` — Elementary Legendre inequality `(p - 1) * v_p(k!) ≤ k` for every prime `p` and `k`.
5. `W3PadicFrobenius.qChoose_pInt_and_mod` — Modular lifting: for prime `p ∤ b`, `e > v_p(k!)`, `b m ≡ a (mod p^e)`, `C(a/b, k)` is `p`-integral and `≡ C(m, k) (mod p)`.
6. `W3PadicFrobenius.a_gf_pInt_gt_three` — `p`-integrality `¬ p ∣ (a_gf n).den` for all primes `p > 3` and all `n`.
7. `W3PadicFrobenius.c_gf_pInt_gt_three` — `p`-integrality `¬ p ∣ (c_gf n).den` for all primes `p > 3` and all `n`.
8. `W3PadicFrobenius.u_series_eq_two_adic_sum` — Exact all-`s`, all-`n` polynomial identity `u_series s n = ∑_{k=0}^n C(s, k)(-8)^k C(2s - 2k, n - k)`.
9. `W3PadicFrobenius.a_gf_two_int` — `2`-integrality `¬ 2 ∣ (a_gf n).den` for all `n`.
10. `W3PadicFrobenius.c_gf_two_int` — `2`-integrality `¬ 2 ∣ (c_gf n).den` for all `n`.
11. `W3PadicFrobenius.A_seq_cleared_by_pow_three` — Exact integer clearing `∃ z : ℤ, 3^{⌊3n/4⌋} * A_seq n = z` for all `n`.
12. `W3PadicFrobenius.A_seq_den_dvd_pow_three` — Exact divisibility `(A_seq n).den ∣ 3^{⌊3n/4⌋}` for all `n` (proving `A_n ∈ ℤ[1/3]` with explicit upper-bound exponent).
13. `W3PadicFrobenius.c_gf_cleared_by_pow_three` — Exact integer clearing `∃ z : ℤ, 3^{⌊3n/4⌋} * c_gf n = z` for all `n`.
14. `W3PadicFrobenius.u_series_qModP_eq_zero_of_mod_gt` — General Frobenius vanishing theorem in `(ZMod p)[X]`: if `b r ≡ a (mod p)` (`r < p`) and `2r < n % p`, then `u_series (a/b) n ≡ 0 (mod p)`.
15. `W3PadicFrobenius.c_gf_qModP_eq_zero_of_mod6_eq5` — Frobenius Case 1: for prime `p ≡ 5 (mod 6)` and `h ≥ 1`, `c_{hp - 1} ≡ 0 (mod p)`.
16. `W3PadicFrobenius.a_gf_qModP_eq_zero_of_mod6_eq1` — Frobenius Case 2: for prime `p ≡ 1 (mod 6)`, `hp ≤ n`, and `n % p > (p - 1)/3`, `a_{n - hp} ≡ 0 (mod p)`.
17. `W3PadicFrobenius.B_seq_large_prime_screen` — Master all-`n` prime-screening theorem: for prime `p > 3` with `p ≤ n < p^2`, `p ∣ (B_seq n).den → p % 6 = 1 ∧ n % p ≤ (p - 1) / 3`.
18. `W3PadicFrobenius.w3DenBound_pos` — Strict positivity `0 < w3DenBound n` of the screened multiplier.
19. `W3PadicFrobenius.w3DenBound_clears_A_and_B` — Master all-`n` simultaneous clearing theorem: `w3DenBound n * A_seq n ∈ ℤ` and `w3DenBound n * B_seq n ∈ ℤ` for EVERY `n : ℕ`.

### 2.3 `W3EffectiveTransfer` (12 exported targets)

1. `W3EffectiveTransfer.exists_nonzero_form_of_casorati` — Adjacent Casorati nonvanishing guarantees `|a_j p + b_j q| ≥ 1` for some `j ∈ {n, n+1}`.
2. `W3EffectiveTransfer.effective_irrationality_transfer_from_N0` — General threshold effective transfer theorem for `n ≥ N_0`, `exp(α N_0) ≤ 2 C_1 q`.
3. `W3EffectiveTransfer.effective_irrationality_transfer` — General all-`q ≥ 1` effective transfer theorem (`N_0 = 0`, `C_1 ≥ 1/2`).
4. `W3EffectiveTransfer.artanhSum_le_log` — Calculus-proved lower bound `artanhSum M t ≤ log((1+t)/(1-t))` on `[0, 1)`.
5. `W3EffectiveTransfer.log_le_artanhSum_add` — Calculus-proved upper bound `log((1+t)/(1-t)) ≤ artanhSum M t + 2 t^{2M+3} / ((2M+3)(1-t^2))` on `[0, 1)`.
6. `W3EffectiveTransfer.log_two_bounds` — Certified 13-digit enclosure `69314718055994 / 10^14 < log 2 < 69314718055995 / 10^14`.
7. `W3EffectiveTransfer.lambda_w3_bounds` — Certified 13-digit enclosure `176274717403905 / 10^14 < log(3 + 2√2) < 176274717403912 / 10^14`.
8. `W3EffectiveTransfer.w3_exponent_lt` — Unconditional real proof of `0 < λ - δ` and `1 + (λ + δ)/(λ - δ) < 49225204 / 10000000` (`4.9225204`).
9. `W3EffectiveTransfer.w3_effective_measure_of_analytic_bounds` — End-to-end instantiation for `W_3 = w3Integral 0`, combining `W3EffectiveCore`, `W3PadicFrobenius`, and the analytic growth bounds to yield `|w3Integral 0 - p/q| ≥ c · q^{-4.9225204}` for all `q ≥ Q_0`.
10. `W3EffectiveTransfer.zeta3_series_lt` — Certified 14-term telescoping upper bound `∑' n : ℕ, ((n + 1 : ℝ)^3)⁻¹ < 12020569033 / 10^10`.
11. `W3EffectiveTransfer.apery_zeta3_constants_certified` — Certified real proof that `1 + γ/α < 17.2393978922` and `(4 exp(2γ) (4 z_3)^{γ/α})⁻¹ > 3.578983 × 10⁻¹⁸` for `z_3 ≤ 1.2020569033`.
12. `W3EffectiveTransfer.apery_zeta3_all_q_effective_bound` — Conditional all-`q ≥ 1` transfer theorem for Apéry's `ζ(3)` parameters: quantifying over any `z_3, A, B, D` satisfying `1 ≤ z_3 ≤ 1.2020569033`, integer clearing `D_n A_n, D_n B_n ∈ ℤ`, adjacent Casorati nonvanishing, and the Beukers/Rosser–Schoenfeld scaled error and height bounds, proves `|z_3 - p/q| ≥ 3.578983e-18 · q^{-17.2393978922} ≥ 3.578983e-18 · q^{-17.239398}` for every `q ≥ 1`, `p ∈ ℤ` (while `zeta3_series_lt` separately certifies `∑' (n+1)^{-3} < 1.2020569033`, and Apéry/Beukers/Rosser–Schoenfeld supply the concrete Tier B inputs).

---

## 3. Epistemic Boundaries (Tier A vs. Tier B)

- **Tier A (100% Machine-Verified in Lean 4.33.1 via Five Verification Checks Across Four Checker Codebases):**
  - Exact recurrence, Casorati closed form and nonvanishing, polynomial & real `HasDerivAt` telescoper, genuine Lebesgue interval integral identity `J_n = A_n W_3 + B_n > 0`, Beta identification `J_0 = 2^{-4/3} B(1/3, 1/3)`, and exponential decay `J_n ≤ W_3 e^{-λ n}` for all `n ∈ ℕ`.
  - Generating-function identification `a_n = A_n`, exact convolution `B_n = -2 ∑_{j=1}^n a_{n-j} c_{j-1}/j`, `p`-integrality (`p > 3`), `2`-integrality, explicit `3`-adic upper bound `den(A_n) ∣ 3^{⌊3n/4⌋}`, Frobenius mod-`p` screening for all primes `p > 3`, and simultaneous integer clearing by the explicit screened multiplier `w3DenBound n` for all `n ∈ ℕ` (including `n = 0`, where `A_0 = 1, B_0 = 0, w3DenBound 0 = 1`).
  - General effective irrationality transfer theorem (both all-`q ≥ 1` and threshold `q ≥ Q_0`), certified `Real` enclosures for `log 2`, `λ = log(3+2√2)`, `W_3` exponent `< 4.9225204`, `ζ(3) < 1.2020569033`, certified Apéry `ζ(3)` constants (`3.578983 × 10⁻¹⁸`, `17.2393978922`), and conditional all-`q ≥ 1` Apéry transfer theorem.
- **Tier B (Classical Analytic & Arithmetic Inputs Consumed as Explicit Hypotheses in Lean & Proved/Cited in the Companion Paper):**
  - For `W_3`: effective AP prime estimates modulo `3` (Bennett–Martin–O'Bryant–Rechnitzer, `arXiv:1802.00085`) + digamma evaluation `(3/4) log 3 + (ψ(4/3) - ψ(1))/2 = 3/2 - π/(4√3)` yielding `(w3DenBound n : ℝ) ≤ C_d exp((δ + ε) n)` for `n ≥ N_d(ε)`, and Cauchy's integral estimate on `D(z)^{-1/6}` yielding `|A_n| ≤ C_a exp((λ + ε) n)`.
  - For Apéry `ζ(3)`: taking `A_n = q_n, B_n = -p_n, D_n = 2 lcm(1..n)^3` (empty `lcm = 1` at `n = 0`), Apéry's denominator lemma (`D_n A_n, D_n B_n ∈ ℤ`, Apéry 1979), Beukers' 3D integral bound `|q_n ζ(3) - p_n| ≤ ζ(3) α_3^{-n}`, elementary bound `q_n ≤ α_3^n`, Apéry Casorati identity `|q_n p_{n+1} - q_{n+1} p_n| = 6/(n+1)^3`, and Rosser–Schoenfeld Theorem 12 (`log lcm(1..n) ≤ 1.03883 n`).
- **Explicit Scope Notes:**
  - Theorem 1 establishes an all-degree **upper bound** on `μ_eff(W_3) ≤ 4.9225204` in the standard infimum sense (every strictly larger exponent admits an effective threshold `q ≥ q_0(ε)`). Equality for the reduced denominator growth rate remains open, and no endpoint all-`q` constant is claimed for `W_3`.
  - The bound applies to the equianharmonic CM period quotient `W_3 = 2^{-4/3} B(1/3, 1/3)`, NOT to standalone `Γ(1/3)`.

---

## 4. Deliverables & Reproducibility

- Lean 4.33.1 modules:
  - [W3EffectiveCore.lean](lean/W3EffectiveCore.lean)
  - [W3PadicFrobenius.lean](lean/W3PadicFrobenius.lean)
  - [W3EffectiveTransfer.lean](lean/W3EffectiveTransfer.lean)
- Verification harness & receipts:
  - [verify_w3.py](verify_w3.py) (portable runner importing local [verify_p1_lean5_fixed.py](verify_p1_lean5_fixed.py))
  - [MASTER_5CHECKER_SUMMARY.json](receipts/MASTER_5CHECKER_SUMMARY.json)
- Standalone research note:
  - [W3_effective_irrationality.tex](paper/W3_effective_irrationality.tex)
  - [W3_effective_irrationality.pdf](paper/W3_effective_irrationality.pdf)
