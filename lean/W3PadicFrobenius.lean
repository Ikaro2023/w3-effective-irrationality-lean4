import W3EffectiveCore
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify

/-!
# All-`n` Generating-Function Convolution, `p`-Integrality, `3`-Adic Bound, and Frobenius Mod-`p` Screening for `W₃`

This module formalizes the complete arithmetic and `p`-adic proof (all `n : ℕ`, all primes `p`)
controlling the denominators of the `W₃` approximation sequences `A_seq n, B_seq n`:

1. Exact generating-function identification:
   `a_gf n = [z^n](1 - 6z + z^2)^{-1/6} = A_seq n`,
   `c_gf n = [z^n](1 - 6z + z^2)^{-5/6}`,
   `B_seq n = -2 ∑_{j=1}^n a_gf (n - j) * c_gf (j - 1) / j`.
2. Exact `p`-integrality for all primes `p > 3` (`¬ p ∣ (a_gf n).den`, `¬ p ∣ (c_gf n).den`),
   AND exact `2`-integrality (`¬ 2 ∣ (a_gf n).den`, `¬ 2 ∣ (c_gf n).den`) via the exact
   polynomial-in-`s` identity `(1 - 6z + z^2)^s = (1 + z)^{2s} (1 - 8z/(1+z)^2)^s`.
3. Exact `3`-adic denominator bound for ALL `n : ℕ`:
   `(A_seq n).den ∣ 3 ^ ((3 * n) / 4)` (in particular `A_seq n ∈ ℤ[1/3]` with explicit power!)
   and `3 ^ ((3 * n) / 4)` clears `c_gf n` as well.
4. Exact Frobenius mod-`p` screening for ALL primes `p > 3`:
   - If `p ≡ 5 (mod 6)` and `h ≥ 1`, then `p ∣ (c_gf (h * p - 1)).num` (`qModP p = 0`).
   - If `p ≡ 1 (mod 6)`, `h ≥ 1`, `h * p ≤ n`, and `n % p > (p - 1) / 3`, then
     `p ∣ (a_gf (n - h * p)).num` (`qModP p = 0`).
   - Master screening theorem (`B_seq_large_prime_screen`):
     for every prime `p > 3` with `√n < p ≤ n` (i.e., `p ≤ n` and `n < p * p`),
     `p ∣ (B_seq n).den → p % 6 = 1 ∧ n % p ≤ (p - 1) / 3`.
5. Explicit all-`n` screened clearing multiplier `w3DenBound n : ℕ`:
   for every `n ≥ 1`, `w3DenBound n * A_seq n ∈ ℤ` and `w3DenBound n * B_seq n ∈ ℤ`.
-/

open Polynomial Finset BigOperators W3EffectiveCore

namespace W3PadicFrobenius

/-! ## 1. Generalized Binomial Coefficients & Polynomial Identities -/

/-- Generalized rational binomial coefficient `C(s, k) = (∏_{i < k} (s - i)) / k!`. -/
def qChoose (s : ℚ) (k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, (s - (i : ℚ))) / (k.factorial : ℚ)

/-- Polynomial version of `qChoose` in `ℚ[X]`. -/
noncomputable def choosePoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℚ))

theorem choosePoly_eval (k : ℕ) (s : ℚ) : (choosePoly k).eval s = qChoose s k := by
  simp only [choosePoly, qChoose, eval_mul, eval_C, eval_prod, eval_sub, eval_X, div_eq_inv_mul]

theorem qChoose_zero (s : ℚ) : qChoose s 0 = 1 := by
  simp [qChoose]

theorem qChoose_one (s : ℚ) : qChoose s 1 = s := by
  simp [qChoose]

theorem qChoose_succ (s : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * qChoose s (k + 1) = (s - (k : ℚ)) * qChoose s k := by
  simp only [qChoose, Finset.prod_range_succ, Nat.factorial_succ]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hf, hk]

theorem qChoose_nat (m k : ℕ) : qChoose (m : ℚ) k = (Nat.choose m k : ℚ) := by
  induction k with
  | zero => simp [qChoose_zero]
  | succ j ih =>
    have hstep := qChoose_succ (m : ℚ) j
    rw [ih] at hstep
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hj
    rw [hstep]
    by_cases hjm : j < m
    · have hnat : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
        Nat.choose_succ_right_eq m j
      have hcast : ((m.choose (j + 1) : ℚ) * ((j : ℚ) + 1)) =
          (m.choose j : ℚ) * ((m : ℚ) - (j : ℚ)) := by
        have hsub : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := Nat.cast_sub (le_of_lt hjm)
        rw [← hsub]
        exact_mod_cast hnat
      linarith
    · push Not at hjm
      have hc1 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rcases eq_or_lt_of_le hjm with rfl | hlt
      · simp
      · have hc0 : m.choose j = 0 := Nat.choose_eq_zero_of_lt hlt
        simp [hc0, hc1]

/-! ## 2. Generating-Function Polynomials `D(X) = 1 - 6X + X²` and Exact Convolution -/

/-- `P(X) = -6X + X²`. -/
noncomputable def P_poly : ℚ[X] := -C 6 * X + X ^ 2

/-- `D(X) = 1 - 6X + X² = 1 + P(X)`. -/
noncomputable def D_poly : ℚ[X] := 1 + P_poly

theorem D_poly_eq : D_poly = 1 - C 6 * X + X ^ 2 := by
  simp only [D_poly, P_poly]; ring

theorem P_poly_eq_X_mul : P_poly = X * (X - C 6) := by
  simp only [P_poly]; ring

theorem P_poly_pow_coeff_eq_zero {k m : ℕ} (h : m < k) : (P_poly ^ k).coeff m = 0 := by
  rw [P_poly_eq_X_mul, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [h]

theorem coeff_mul_P_poly_pow_eq_zero (R : ℚ[X]) {k m : ℕ} (h : m < k) :
    (R * P_poly ^ k).coeff m = 0 := by
  have hre : R * P_poly ^ k = X ^ k * (R * (X - C 6) ^ k) := by
    rw [P_poly_eq_X_mul, mul_pow]; ring
  rw [hre, Polynomial.coeff_X_pow_mul', if_neg (by omega)]

/-- Degree-`N` truncated binomial expansion `∑_{k=0}^N C(s, k) P(X)^k` of `D(X)^s`. -/
noncomputable def U_trunc (s : ℚ) (N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (N + 1), C (qChoose s k) * P_poly ^ k

/-- Explicit coefficient `[z^n](1 - 6z + z²)^s`. -/
noncomputable def u_series (s : ℚ) (n : ℕ) : ℚ :=
  (U_trunc s n).coeff n

/-- `a_n = [z^n](1 - 6z + z²)^{-1/6}`. -/
noncomputable def a_gf (n : ℕ) : ℚ := u_series (-(1 : ℚ) / 6) n

/-- `c_n = [z^n](1 - 6z + z²)^{-5/6}`. -/
noncomputable def c_gf (n : ℕ) : ℚ := u_series (-(5 : ℚ) / 6) n

/-- Convolution formula `-2 ∑_{j=1}^n a_{n-j} c_{j-1} / j`. -/
noncomputable def b_conv (n : ℕ) : ℚ :=
  -2 * ∑ j ∈ Finset.Icc 1 n, a_gf (n - j) * c_gf (j - 1) / (j : ℚ)

theorem U_trunc_coeff_eq (s : ℚ) {n N : ℕ} (h : n ≤ N) :
    (U_trunc s N).coeff n = u_series s n := by
  simp only [U_trunc, u_series, finsetSum_coeff]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ h)
  symm
  refine Finset.sum_subset hsub ?_
  intro k _ hk
  have hnk : n < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [Polynomial.coeff_C_mul, P_poly_pow_coeff_eq_zero hnk, mul_zero]

theorem P_poly_pow_coeff_formula (k n : ℕ) :
    (P_poly ^ k).coeff n =
      if k ≤ n ∧ n ≤ 2 * k then (Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n) else 0 := by
  have hbin : (X - C (6 : ℚ)) ^ k =
      ∑ j ∈ Finset.range (k + 1), C ((Nat.choose k j : ℚ) * (-6 : ℚ) ^ (k - j)) * X ^ j := by
    have h1 : X - C (6 : ℚ) = X + C (-6 : ℚ) := by simp [sub_eq_add_neg]
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← C_pow, ← C_eq_natCast, map_mul]
    ring
  rw [P_poly_eq_X_mul, mul_pow, hbin, Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [finsetSum_coeff]
    have hmem : n - k ∈ Finset.range (k + 1) := by
      simp only [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (n - k)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      have hexp : k - (n - k) = 2 * k - n := by omega
      rw [hexp]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
    · intro habs; exact absurd hmem habs
  · rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hne : j ≠ n - k := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
  · omega
  · rfl

theorem u_series_eq_sum (s : ℚ) (n : ℕ) :
    u_series s n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
        qChoose s k * (Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n) := by
  simp only [u_series, U_trunc, finsetSum_coeff, Polynomial.coeff_C_mul,
    P_poly_pow_coeff_formula]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases h2 : n ≤ 2 * k
  · simp [hkn, h2, mul_assoc]
  · simp [h2]

theorem u_series_zero (s : ℚ) : u_series s 0 = 1 := by
  simp [u_series_eq_sum, qChoose_zero]

theorem u_series_one (s : ℚ) : u_series s 1 = -6 * s := by
  rw [u_series_eq_sum]
  have hf : (Finset.range 2).filter (fun k => 1 ≤ 2 * k) = {1} := by decide
  rw [hf, Finset.sum_singleton, qChoose_one]
  norm_num; ring

/-- Exact polynomial ODE for the truncated expansion `U_trunc s N`:
`D(X) · U_N'(X) = s · P'(X) · U_N(X) - (s - N) C(s, N) P'(X) P(X)^N`. -/
theorem U_trunc_ode (s : ℚ) (N : ℕ) :
    D_poly * Polynomial.derivative (U_trunc s N) =
      C s * Polynomial.derivative P_poly * U_trunc s N -
        C ((s - (N : ℚ)) * qChoose s N) * Polynomial.derivative P_poly * P_poly ^ N := by
  induction N with
  | zero =>
    simp [U_trunc, D_poly, qChoose_zero]
  | succ m ih =>
    have hsplit : U_trunc s (m + 1) = U_trunc s m + C (qChoose s (m + 1)) * P_poly ^ (m + 1) := by
      simp [U_trunc, Finset.sum_range_succ]
    rw [hsplit, Polynomial.derivative_add, mul_add, ih]
    have hder : Polynomial.derivative (C (qChoose s (m + 1)) * P_poly ^ (m + 1)) =
        C (((m : ℚ) + 1) * qChoose s (m + 1)) * Polynomial.derivative P_poly * P_poly ^ m := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      push_cast
      rw [map_mul, map_add, map_natCast, map_one]
      ring
    rw [hder, qChoose_succ s m]
    have hstep2 : ((m : ℚ) + 1) * qChoose s (m + 1) = (s - (m : ℚ)) * qChoose s m :=
      qChoose_succ s m
    have hD : D_poly = 1 + P_poly := rfl
    rw [hD]
    have hC1 : C (s - ((m : ℚ) + 1)) * C (qChoose s (m + 1)) =
        C ((s - ((m + 1 : ℕ) : ℚ)) * qChoose s (m + 1)) := by
      rw [← map_mul]; push_cast; rfl
    have hC2 : C ((s - (m : ℚ)) * qChoose s m) =
        C (((m : ℚ) + 1) * qChoose s (m + 1)) := by rw [hstep2]
    have hC3 : C s * C (qChoose s (m + 1)) - C (((m : ℚ) + 1) * qChoose s (m + 1)) =
        C ((s - ((m + 1 : ℕ) : ℚ)) * qChoose s (m + 1)) := by
      rw [← map_mul, ← map_sub]
      congr 1; push_cast; ring
    rw [mul_add]
    calc
      C s * Polynomial.derivative P_poly * U_trunc s m -
          C ((s - (m : ℚ)) * qChoose s m) * Polynomial.derivative P_poly * P_poly ^ m +
          (1 + P_poly) *
            (C ((s - (m : ℚ)) * qChoose s m) * Polynomial.derivative P_poly * P_poly ^ m)
        = C s * Polynomial.derivative P_poly * U_trunc s m +
            C ((s - (m : ℚ)) * qChoose s m) * Polynomial.derivative P_poly * P_poly ^ (m + 1) := by
          rw [pow_succ]; ring
      _ = C s * Polynomial.derivative P_poly * U_trunc s m +
            C (((m : ℚ) + 1) * qChoose s (m + 1)) * Polynomial.derivative P_poly *
              P_poly ^ (m + 1) := by rw [hC2]
      _ = C s * Polynomial.derivative P_poly * U_trunc s m +
            C s * Polynomial.derivative P_poly * (C (qChoose s (m + 1)) * P_poly ^ (m + 1)) -
            C ((s - ((m + 1 : ℕ) : ℚ)) * qChoose s (m + 1)) * Polynomial.derivative P_poly *
              P_poly ^ (m + 1) := by
          rw [← hC3]; ring

theorem P_poly_derivative : Polynomial.derivative P_poly = -C 6 + C 2 * X := by
  simp only [P_poly, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_neg,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow]
  ring

theorem u_series_recurrence (s : ℚ) (n : ℕ) :
    ((n : ℚ) + 2) * u_series s (n + 2) =
      6 * ((n : ℚ) + 1 - s) * u_series s (n + 1) + (2 * s - (n : ℚ)) * u_series s n := by
  have hode := congr_arg (fun p => p.coeff (n + 1)) (U_trunc_ode s (n + 2))
  have hrem : (C ((s - ((n + 2 : ℕ) : ℚ)) * qChoose s (n + 2)) *
      Polynomial.derivative P_poly * P_poly ^ (n + 2)).coeff (n + 1) = 0 :=
    coeff_mul_P_poly_pow_eq_zero _ (by omega)
  rw [Polynomial.coeff_sub, hrem, sub_zero] at hode
  -- Compute LHS coeff (n + 1) of (1 - 6X + X^2) * derivative (U_trunc s (n+2))
  have hL : (D_poly * Polynomial.derivative (U_trunc s (n + 2))).coeff (n + 1) =
      ((n : ℚ) + 2) * u_series s (n + 2) - 6 * ((n : ℚ) + 1) * u_series s (n + 1) +
        (n : ℚ) * u_series s n := by
    rw [D_poly_eq, add_mul, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub]
    have hc1 : (Polynomial.derivative (U_trunc s (n + 2))).coeff (n + 1) =
        ((n : ℚ) + 2) * u_series s (n + 2) := by
      rw [Polynomial.coeff_derivative, U_trunc_coeff_eq s (le_refl _)]
      push_cast; ring
    have hc2 : (C (6 : ℚ) * X * Polynomial.derivative (U_trunc s (n + 2))).coeff (n + 1) =
        6 * ((n : ℚ) + 1) * u_series s (n + 1) := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative, U_trunc_coeff_eq s (by omega)]
      ring
    have hc3 : (X ^ 2 * Polynomial.derivative (U_trunc s (n + 2))).coeff (n + 1) =
        (n : ℚ) * u_series s n := by
      cases n with
      | zero =>
        rw [Polynomial.coeff_X_pow_mul']
        simp
      | succ m =>
        rw [Polynomial.coeff_X_pow_mul']
        have hle : 2 ≤ m + 1 + 1 := by omega
        rw [if_pos hle]
        have hsub : m + 1 + 1 - 2 = m := by omega
        rw [hsub, Polynomial.coeff_derivative, U_trunc_coeff_eq s (by omega)]
        push_cast; ring
    rw [hc1, hc2, hc3]
  have hR : (C s * Polynomial.derivative P_poly * U_trunc s (n + 2)).coeff (n + 1) =
      -6 * s * u_series s (n + 1) + 2 * s * u_series s n := by
    rw [P_poly_derivative]
    have hsplit : C s * (-C (6 : ℚ) + C 2 * X) * U_trunc s (n + 2) =
        C (-6 * s) * U_trunc s (n + 2) + C (2 * s) * (X * U_trunc s (n + 2)) := by
      simp only [map_mul, map_neg, map_ofNat]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, U_trunc_coeff_eq s (by omega), U_trunc_coeff_eq s (by omega)]
  rw [hL, hR] at hode
  linarith

/-- Exact generating-function identification `a_gf n = A_seq n` for ALL `n : ℕ`. -/
theorem a_gf_eq_A_seq (n : ℕ) : a_gf n = A_seq n := by
  refine w3Rec_unique a_gf 1 1 ?_ ?_ ?_ n
  · simp [a_gf, u_series_zero]
  · simp [a_gf, u_series_one]; norm_num
  · intro m
    have h := u_series_recurrence (-(1 : ℚ) / 6) m
    simp only [a_gf] at *
    linarith

/-- Helper: `D(X) · U_{-1/6, N}(X) · U_{-5/6, N}(X) ≡ 1 (mod X^N)`. -/
theorem D_mul_AC_coeff {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (D_poly * U_trunc (-(1 : ℚ) / 6) N * U_trunc (-(5 : ℚ) / 6) N).coeff m = 0 := by
  set A := U_trunc (-(1 : ℚ) / 6) N
  set C_p := U_trunc (-(5 : ℚ) / 6) N
  set Q := D_poly * A * C_p
  have hdQ : Polynomial.derivative Q =
      Polynomial.derivative P_poly * A * C_p +
      (D_poly * Polynomial.derivative A) * C_p +
      (D_poly * Polynomial.derivative C_p) * A := by
    have hdD : Polynomial.derivative D_poly = Polynomial.derivative P_poly := by
      simp [D_poly, Polynomial.derivative_add, Polynomial.derivative_one]
    simp only [Q, Polynomial.derivative_mul, hdD]
    ring
  rw [U_trunc_ode (-(1 : ℚ) / 6) N, U_trunc_ode (-(5 : ℚ) / 6) N] at hdQ
  have hcancel : Polynomial.derivative Q =
      -(C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
          Polynomial.derivative P_poly * P_poly ^ N * C_p +
        C ((-(5 : ℚ) / 6 - (N : ℚ)) * qChoose (-(5 : ℚ) / 6) N) *
          Polynomial.derivative P_poly * P_poly ^ N * A) := by
    rw [hdQ]
    have h1 : C (-(1 : ℚ) / 6) + C (-(5 : ℚ) / 6) = -1 := by
      rw [← map_add]; norm_num
    have h2 : Polynomial.derivative P_poly * A * C_p +
        C (-(1 : ℚ) / 6) * Polynomial.derivative P_poly * A * C_p +
        C (-(5 : ℚ) / 6) * Polynomial.derivative P_poly * C_p * A =
        (1 + (C (-(1 : ℚ) / 6) + C (-(5 : ℚ) / 6))) * Polynomial.derivative P_poly * A * C_p := by
      ring
    rw [h1] at h2
    linear_combination h2
  have hcoeff0 : (Polynomial.derivative Q).coeff (m - 1) = 0 := by
    rw [hcancel, Polynomial.coeff_neg, Polynomial.coeff_add]
    have hterm : ∀ R : ℚ[X], (R * P_poly ^ N).coeff (m - 1) = 0 := by
      intro R
      rw [P_poly_eq_X_mul, mul_pow]
      have hre : R * (X ^ N * (X - C 6) ^ N) = X ^ N * (R * (X - C 6) ^ N) := by ring
      rw [hre, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    have h1 : (C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
        Polynomial.derivative P_poly * P_poly ^ N * C_p).coeff (m - 1) = 0 := by
      have : C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
          Polynomial.derivative P_poly * P_poly ^ N * C_p =
          (C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
            Polynomial.derivative P_poly * C_p) * P_poly ^ N := by ring
      rw [this, hterm]
    have h2 : (C ((-(5 : ℚ) / 6 - (N : ℚ)) * qChoose (-(5 : ℚ) / 6) N) *
        Polynomial.derivative P_poly * P_poly ^ N * A).coeff (m - 1) = 0 := by
      have : C ((-(5 : ℚ) / 6 - (N : ℚ)) * qChoose (-(5 : ℚ) / 6) N) *
          Polynomial.derivative P_poly * P_poly ^ N * A =
          (C ((-(5 : ℚ) / 6 - (N : ℚ)) * qChoose (-(5 : ℚ) / 6) N) *
            Polynomial.derivative P_poly * A) * P_poly ^ N := by ring
      rw [this, hterm]
    rw [h1, h2, add_zero, neg_zero]
  rw [Polynomial.coeff_derivative] at hcoeff0
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
    rw [Nat.cast_sub hm1]; push_cast; ring
  rw [hm_eq, hm_cast] at hcoeff0
  have hmne : (m : ℚ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp (by rw [mul_comm]; exact hcoeff0)).resolve_left hmne

/-- Exact convolution identity `B_seq n = -2 ∑_{j=1}^n a_{n-j} c_{j-1} / j` for ALL `n : ℕ`. -/
theorem b_conv_eq_B_seq (n : ℕ) : b_conv n = B_seq n := by
  refine w3Rec_unique b_conv 0 (-2) ?_ ?_ ?_ n
  · simp [b_conv]
  · simp [b_conv, a_gf, c_gf, u_series_zero]
  · intro m
    set N := m + 3
    set A := U_trunc (-(1 : ℚ) / 6) N
    set C_p := U_trunc (-(5 : ℚ) / 6) N
    set V : ℚ[X] := ∑ j ∈ Finset.Icc 1 N, C (-2 * c_gf (j - 1) / (j : ℚ)) * X ^ j
    set B := A * V
    have hV_coeff : ∀ k : ℕ, V.coeff k =
        if 1 ≤ k ∧ k ≤ N then -2 * c_gf (k - 1) / (k : ℚ) else 0 := by
      intro k
      simp only [V, finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : 1 ≤ k ∧ k ≤ N
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro habs; exact absurd (Finset.mem_Icc.mpr hk) habs
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : k ≠ j := by intro h; subst h; exact hk (Finset.mem_Icc.mp hj)
        simp [hne]
    have hB_coeff : ∀ k ≤ N, B.coeff k = b_conv k := by
      intro k hkN
      simp only [B, b_conv, Polynomial.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hswap : ∑ x ∈ Finset.range (k + 1), A.coeff x * V.coeff (k - x) =
          ∑ j ∈ Finset.range (k + 1), A.coeff (k - j) * V.coeff j := by
        refine Finset.sum_bij (fun x _ => k - x) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_range] at hx1 hx2; omega
        · intro j hj; refine ⟨k - j, ?_, ?_⟩
          · simp only [Finset.mem_range] at hj ⊢; omega
          · simp only [Finset.mem_range] at hj; omega
        · intro x hx; simp only [Finset.mem_range] at hx
          have : k - (k - x) = x := by omega
          rw [this]
      rw [hswap]
      rw [Finset.mul_sum]
      have hsub : Finset.Icc 1 k ⊆ Finset.range (k + 1) := by
        intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        rw [hV_coeff j, if_pos ⟨hj1, le_trans hjk hkN⟩,
          U_trunc_coeff_eq (-(1 : ℚ) / 6) (by omega)]
        simp only [a_gf]; ring
      · intro j hj hnot
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        have hj0 : j = 0 := by omega
        subst hj0; simp [hV_coeff]
    have hdV_coeff : ∀ k < N, (Polynomial.derivative V).coeff k = -2 * C_p.coeff k := by
      intro k hkN
      rw [Polynomial.coeff_derivative, hV_coeff (k + 1), if_pos ⟨by omega, by omega⟩,
        U_trunc_coeff_eq (-(5 : ℚ) / 6) (by omega)]
      simp only [c_gf, Nat.add_sub_cancel]
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hk1]
    -- Show (3 * D_poly * derivative B + (X - C 3) * B).coeff (m + 1) = 0!
    have hdB : C 3 * D_poly * Polynomial.derivative B + (X - C 3) * B =
        C 3 * (D_poly * Polynomial.derivative A) * V +
        C 3 * D_poly * A * Polynomial.derivative V +
        (X - C 3) * A * V := by
      simp only [B, Polynomial.derivative_mul]; ring
    rw [U_trunc_ode (-(1 : ℚ) / 6) N] at hdB
    have hcoeff_ode : (C 3 * D_poly * Polynomial.derivative B + (X - C 3) * B).coeff (m + 1) = 0 := by
      -- Simplify the A' part: 3 * (-1/6) * (-6 + 2X) + (X - 3) = 0!
      have hkill : C 3 * (C (-(1 : ℚ) / 6) * Polynomial.derivative P_poly * A) * V +
          (X - C 3) * A * V = 0 := by
        rw [P_poly_derivative]
        have hcoef : C (3 : ℚ) * (C (-(1 : ℚ) / 6) * (-C 6 + C 2 * X)) + (X - C 3) = 0 := by
          have : C (3 : ℚ) * (C (-(1 : ℚ) / 6) * (-C (6 : ℚ) + C (2 : ℚ) * X)) + (X - C 3) =
              C (3 * (-(1 : ℚ) / 6) * (-6)) + C (3 * (-(1 : ℚ) / 6) * 2) * X + X - C 3 := by
            simp only [map_mul, map_neg, map_ofNat]; ring
          rw [this]; norm_num
        calc
          C 3 * (C (-(1 : ℚ) / 6) * (-C 6 + C 2 * X) * A) * V + (X - C 3) * A * V
            = (C 3 * (C (-(1 : ℚ) / 6) * (-C 6 + C 2 * X)) + (X - C 3)) * (A * V) := by ring
          _ = 0 * (A * V) := by rw [hcoef]
          _ = 0 := zero_mul _
      have hsimp : C 3 * D_poly * Polynomial.derivative B + (X - C 3) * B =
          -(C 3 * C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
              Polynomial.derivative P_poly * P_poly ^ N * V) +
          C 3 * (D_poly * A * Polynomial.derivative V) := by
        rw [hdB]; linear_combination hkill
      rw [hsimp, Polynomial.coeff_add, Polynomial.coeff_neg]
      have hrem1 : (C 3 * C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
          Polynomial.derivative P_poly * P_poly ^ N * V).coeff (m + 1) = 0 := by
        have hre : C 3 * C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
            Polynomial.derivative P_poly * P_poly ^ N * V =
            (C 3 * C ((-(1 : ℚ) / 6 - (N : ℚ)) * qChoose (-(1 : ℚ) / 6) N) *
              Polynomial.derivative P_poly * V) * P_poly ^ N := by ring
        rw [hre]
        exact coeff_mul_P_poly_pow_eq_zero _ (by omega)
      have hrem2 : (D_poly * A * Polynomial.derivative V).coeff (m + 1) =
          (-2 : ℚ) * (D_poly * A * C_p).coeff (m + 1) := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hjlt : ij.2 < N := by
          have := Finset.mem_antidiagonal.mp hij
          omega
        rw [hdV_coeff ij.2 hjlt]; ring
      rw [hrem1, neg_zero, zero_add, Polynomial.coeff_C_mul, hrem2,
        D_mul_AC_coeff (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ N)]
      ring
    -- Expand LHS coeff (m + 1) explicitly in terms of b_conv
    have hL : (C 3 * D_poly * Polynomial.derivative B + (X - C 3) * B).coeff (m + 1) =
        3 * ((m : ℚ) + 2) * b_conv (m + 2) - 3 * (6 * (m : ℚ) + 7) * b_conv (m + 1) +
          (3 * (m : ℚ) + 1) * b_conv m := by
      rw [D_poly_eq]
      have hexp : C (3 : ℚ) * (1 - C 6 * X + X ^ 2) * Polynomial.derivative B + (X - C 3) * B =
          C 3 * Polynomial.derivative B - C 18 * (X * Polynomial.derivative B) +
          C 3 * (X ^ 2 * Polynomial.derivative B) + X * B - C 3 * B := by
        simp only [map_ofNat]; ring
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
        hB_coeff (m + 2) (by omega), hB_coeff (m + 1) (by omega), hB_coeff m (by omega)]
      have hx2 : (X ^ 2 * Polynomial.derivative B).coeff (m + 1) = (m : ℚ) * b_conv m := by
        cases m with
        | zero => rw [Polynomial.coeff_X_pow_mul']; simp
        | succ k =>
          rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
          have : k + 1 + 1 - 2 = k := by omega
          rw [this, Polynomial.coeff_derivative, hB_coeff (k + 1) (by omega)]
          push_cast; ring
      rw [hx2]; push_cast; ring
    rw [hL] at hcoeff_ode
    linarith

/-! ## 3. Elementary `p`-Integrality, Reduction Mod `p`, and Legendre Bound -/

/-- `p`-integrality of a rational number: `¬ p ∣ q.den`. -/
def pInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

theorem pInt_iff_exists_mul {p : ℕ} (_hp : p.Prime) (q : ℚ) :
    pInt p q ↔ ∃ m : ℕ, ¬ (p ∣ m) ∧ ∃ z : ℤ, (m : ℚ) * q = (z : ℚ) := by
  constructor
  · intro h
    refine ⟨q.den, h, q.num, ?_⟩
    rw [mul_comm, Rat.mul_den_eq_num]
  · rintro ⟨m, hm, z, hmz⟩ hdiv
    have hqeq : (m : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      calc
        (m : ℚ) * (q.num : ℚ) = (m : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (z : ℚ) * (q.den : ℚ) := by rw [hmz]
    have hz : (m : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hqeq
    have hdvd_z : (q.den : ℤ) ∣ (m : ℤ) * q.num := ⟨z, by linarith⟩
    have hdvd_nat : q.den ∣ m * q.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_z
      simpa [Int.natAbs_mul] using this
    have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have hdm : q.den ∣ m := hcop.dvd_of_dvd_mul_right hdvd_nat
    exact hm (dvd_trans hdiv hdm)

theorem pInt_zero (p : ℕ) (hp : p.Prime) : pInt p 0 := by
  simp [pInt, hp.ne_one]

theorem pInt_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : pInt p (z : ℚ) := by
  simp [pInt, hp.ne_one]

theorem pInt_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : pInt p (n : ℚ) := by
  simp [pInt, hp.ne_one]

theorem pInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) := by
  rw [pInt_iff_exists_mul hp] at hx hy ⊢
  rcases hx with ⟨m1, hm1, z1, hz1⟩
  rcases hy with ⟨m2, hm2, z2, hz2⟩
  refine ⟨m1 * m2, fun h => (hp.dvd_mul.mp h).elim hm1 hm2, (m2 : ℤ) * z1 + (m1 : ℤ) * z2, ?_⟩
  push_cast
  linear_combination (m2 : ℚ) * hz1 + (m1 : ℚ) * hz2

theorem pInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) := by
  rw [pInt_iff_exists_mul hp] at hx hy ⊢
  rcases hx with ⟨m1, hm1, z1, hz1⟩
  rcases hy with ⟨m2, hm2, z2, hz2⟩
  refine ⟨m1 * m2, fun h => (hp.dvd_mul.mp h).elim hm1 hm2, z1 * z2, ?_⟩
  push_cast
  calc
    (m1 : ℚ) * (m2 : ℚ) * (x * y) = ((m1 : ℚ) * x) * ((m2 : ℚ) * y) := by ring
    _ = (z1 : ℚ) * (z2 : ℚ) := by rw [hz1, hz2]

theorem pInt_neg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : pInt p x) : pInt p (-x) := by
  have : -x = (-1 : ℤ) * x := by ring
  rw [this]
  exact pInt_mul hp (pInt_intCast hp (-1)) hx

theorem pInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pInt_zero p hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pInt_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem pInt_div_nat {p : ℕ} (hp : p.Prime) {x : ℚ} {d : ℕ} (hx : pInt p x) (hd : ¬ (p ∣ d)) :
    pInt p (x / (d : ℚ)) := by
  rw [pInt_iff_exists_mul hp] at hx ⊢
  rcases hx with ⟨m, hm, z, hz⟩
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0
    have : d = 0 := Nat.cast_eq_zero.mp h0
    subst this; exact hd (dvd_zero p)
  refine ⟨m * d, fun h => (hp.dvd_mul.mp h).elim hm hd, z, ?_⟩
  push_cast
  calc
    (m : ℚ) * (d : ℚ) * (x / (d : ℚ)) = (m : ℚ) * x := by field_simp [hd0]
    _ = (z : ℚ) := hz

/-- Reduction of a rational number modulo `p` in `ZMod p`. -/
noncomputable def qModP (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

theorem qModP_eq_of_mul {p : ℕ} (hp : p.Prime) {q : ℚ} {m : ℕ} {z : ℤ}
    (hm : ¬ (p ∣ m)) (hmz : (m : ℚ) * q = (z : ℚ)) :
    qModP p q = (z : ZMod p) * ((m : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : pInt p q := (pInt_iff_exists_mul hp q).mpr ⟨m, hm, z, hmz⟩
  have hmne : (m : ZMod p) ≠ 0 := by
    intro h0; exact hm ((ZMod.natCast_eq_zero_iff m p).mp h0)
  have hdne : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hqeq : (m : ℤ) * q.num = z * (q.den : ℤ) := by
    have h1 : (m : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
      calc
        (m : ℚ) * (q.num : ℚ) = (m : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (z : ℚ) * (q.den : ℚ) := by rw [hmz]
    exact_mod_cast h1
  have hmod : (m : ZMod p) * (q.num : ZMod p) = (z : ZMod p) * (q.den : ZMod p) := by
    have := congr_arg (fun t : ℤ => (t : ZMod p)) hqeq
    simpa using this
  simp only [qModP]
  calc
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹
      = ((m : ZMod p)⁻¹ * ((m : ZMod p) * (q.num : ZMod p))) * (q.den : ZMod p)⁻¹ := by
        rw [← mul_assoc, inv_mul_cancel₀ hmne, one_mul]
    _ = ((m : ZMod p)⁻¹ * ((z : ZMod p) * (q.den : ZMod p))) * (q.den : ZMod p)⁻¹ := by rw [hmod]
    _ = (z : ZMod p) * (m : ZMod p)⁻¹ * ((q.den : ZMod p) * (q.den : ZMod p)⁻¹) := by ring
    _ = (z : ZMod p) * (m : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hdne, mul_one]

theorem qModP_intCast {p : ℕ} (hp : p.Prime) (z : ℤ) : qModP p (z : ℚ) = (z : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [qModP_eq_of_mul hp (m := 1) (z := z) (by simp [hp.ne_one]) (by simp)]
  simp

theorem qModP_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : qModP p (n : ℚ) = (n : ZMod p) := by
  simpa using qModP_intCast hp (n : ℤ)

theorem qModP_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    qModP p (x + y) = qModP p x + qModP p y := by
  have : Fact p.Prime := ⟨hp⟩
  rw [pInt_iff_exists_mul hp] at hx hy
  rcases hx with ⟨m1, hm1, z1, hz1⟩
  rcases hy with ⟨m2, hm2, z2, hz2⟩
  have h1 : (m1 : ZMod p) ≠ 0 := fun h0 => hm1 ((ZMod.natCast_eq_zero_iff m1 p).mp h0)
  have h2 : (m2 : ZMod p) ≠ 0 := fun h0 => hm2 ((ZMod.natCast_eq_zero_iff m2 p).mp h0)
  have hm12 : ¬ (p ∣ m1 * m2) := fun h => (hp.dvd_mul.mp h).elim hm1 hm2
  have hsum : ((m1 * m2 : ℕ) : ℚ) * (x + y) = (((m2 : ℤ) * z1 + (m1 : ℤ) * z2 : ℤ) : ℚ) := by
    push_cast; linear_combination (m2 : ℚ) * hz1 + (m1 : ℚ) * hz2
  rw [qModP_eq_of_mul hp hm12 hsum, qModP_eq_of_mul hp hm1 hz1, qModP_eq_of_mul hp hm2 hz2]
  push_cast
  field_simp [h1, h2]

theorem qModP_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    qModP p (x * y) = qModP p x * qModP p y := by
  have : Fact p.Prime := ⟨hp⟩
  rw [pInt_iff_exists_mul hp] at hx hy
  rcases hx with ⟨m1, hm1, z1, hz1⟩
  rcases hy with ⟨m2, hm2, z2, hz2⟩
  have hm12 : ¬ (p ∣ m1 * m2) := fun h => (hp.dvd_mul.mp h).elim hm1 hm2
  have hprod : ((m1 * m2 : ℕ) : ℚ) * (x * y) = ((z1 * z2 : ℤ) : ℚ) := by
    push_cast
    calc
      (m1 : ℚ) * (m2 : ℚ) * (x * y) = ((m1 : ℚ) * x) * ((m2 : ℚ) * y) := by ring
      _ = (z1 : ℚ) * (z2 : ℚ) := by rw [hz1, hz2]
  rw [qModP_eq_of_mul hp hm12 hprod, qModP_eq_of_mul hp hm1 hz1, qModP_eq_of_mul hp hm2 hz2]
  push_cast
  rw [mul_inv_rev]
  ring

theorem qModP_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) :
    qModP p (∑ i ∈ s, f i) = ∑ i ∈ s, qModP p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qModP_intCast hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      qModP_add hp (hf a (Finset.mem_insert_self a s))
        (pInt_sum hp s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- If `q` is `p`-integral and `qModP p q = 0`, then `q / p` is STILL `p`-integral! -/
theorem pInt_div_prime_of_qModP_zero {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hq : pInt p q) (hzero : qModP p q = 0) : pInt p (q / (p : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdne : (q.den : ZMod p) ≠ 0 := fun h0 => hq ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hnum0 : (q.num : ZMod p) = 0 := by
    have h := congr_arg (· * (q.den : ZMod p)) hzero
    simp only [qModP, zero_mul, mul_assoc, inv_mul_cancel₀ hdne, mul_one] at h
    exact h
  have hdvd : (p : ℤ) ∣ q.num := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp hnum0
  rcases hdvd with ⟨t, ht⟩
  rw [pInt_iff_exists_mul hp]
  refine ⟨q.den, hq, t, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqt : (q.den : ℚ) * q = (p : ℚ) * (t : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num, ht]; push_cast; rfl
  calc
    (q.den : ℚ) * (q / (p : ℚ)) = ((q.den : ℚ) * q) / (p : ℚ) := by ring
    _ = ((p : ℚ) * (t : ℚ)) / (p : ℚ) := by rw [hqt]
    _ = (t : ℚ) := by field_simp [hp0]

/-- Elementary Legendre inequality: `(p - 1) * v_p(k!) ≤ k` for every prime `p` and `k : ℕ`. -/
theorem legendre_factorial_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * (k.factorial).factorization p ≤ k := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · -- Split 1..n into multiples of p and non-multiples of p
      have hfac_rec : (n.factorial).factorization p = n / p + ((n / p).factorial).factorization p := by
        -- Prove (∏_{i=1}^n i).factorization p = n/p + (n/p)!.factorization p
        have hprod : n.factorial = ∏ i ∈ Finset.Icc 1 n, i := by
          clear ih hn
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Nat.factorial_succ, ihm, Finset.prod_Icc_succ_top (by omega)]
            ring
        rw [hprod]
        have hnz : ∀ i ∈ Finset.Icc 1 n, i ≠ 0 := fun i hi => by
          have := (Finset.mem_Icc.mp hi).1; omega
        rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun i => p ∣ i)]
        have hnot : ∑ x ∈ (Finset.Icc 1 n).filter (fun i => ¬ (p ∣ i)), x.factorization p = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hnd : ¬ (p ∣ x) := (Finset.mem_filter.mp hx).2
          exact Nat.factorization_eq_zero_of_not_dvd hnd
        rw [hnot, add_zero]
        have hbij : ∑ x ∈ (Finset.Icc 1 n).filter (fun i => p ∣ i), x.factorization p =
            ∑ j ∈ Finset.Icc 1 (n / p), (p * j).factorization p := by
          refine Finset.sum_bij (fun x _ => x / p) ?_ ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hmem, hd⟩
            rcases Finset.mem_Icc.mp hmem with ⟨hx1, hxn⟩
            rcases hd with ⟨j, rfl⟩
            have hj1 : 1 ≤ j := by
              by_contra h0; push Not at h0
              have : j = 0 := by omega
              subst this; omega
            have hjn : j ≤ n / p := by
              rw [Nat.le_div_iff_mul_le hp.pos]; linarith
            rw [Nat.mul_div_cancel_left j hp.pos]
            exact Finset.mem_Icc.mpr ⟨hj1, hjn⟩
          · intro x1 hx1 x2 hx2 hdiv
            have hd1 : p ∣ x1 := (Finset.mem_filter.mp hx1).2
            have hd2 : p ∣ x2 := (Finset.mem_filter.mp hx2).2
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv]
          · intro j hj
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
            refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp.pos⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p j⟩
            · nlinarith [hp.two_le]
            · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hjn
          · intro x hx
            have hd : p ∣ x := (Finset.mem_filter.mp hx).2
            rw [Nat.mul_div_cancel' hd]
        rw [hbij]
        have hsum_step : ∑ j ∈ Finset.Icc 1 (n / p), (p * j).factorization p =
            n / p + ∑ j ∈ Finset.Icc 1 (n / p), j.factorization p := by
          have hterm : ∀ j ∈ Finset.Icc 1 (n / p),
              (p * j).factorization p = 1 + j.factorization p := by
            intro j hj
            have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
            rw [Nat.factorization_mul hp.ne_zero hj0, Finsupp.add_apply,
              hp.factorization_self]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
            Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel]
        rw [hsum_step]
        congr 1
        have hprod2 : (n / p).factorial = ∏ j ∈ Finset.Icc 1 (n / p), j := by
          clear ih hn hprod hnz hnot hbij hsum_step
          induction (n / p) with
          | zero => simp
          | succ m ihm =>
            rw [Nat.factorial_succ, ihm, Finset.prod_Icc_succ_top (by omega)]
            ring
        rw [hprod2, Nat.factorization_prod (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega),
          Finsupp.finsetSum_apply]
      rw [hfac_rec, mul_add]
      have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hsub := ih (n / p) hlt
      have hdiv : p * (n / p) ≤ n := Nat.mul_div_le n p
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hre : (p - 1) * (n / p) + (n / p) = p * (n / p) := by
        zify [hp1]; ring
      omega

/-! ## 4. Master `qChoose` `p`-Integrality & Congruence Modulo `p` -/

/-- Expanding a shifted falling product preserves integrality and separates out `p^e`. -/
private theorem falling_prod_shift (m t : ℤ) (b p e : ℕ) (hb0 : (b : ℚ) ≠ 0) (k : ℕ) :
    ∃ C : ℤ, (b : ℚ) ^ k * ∏ i ∈ Finset.range k, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ)) =
      (b : ℚ) ^ k * ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) + (p : ℚ) ^ e * (C : ℚ) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    rcases ih with ⟨C, hC⟩
    set P0 : ℤ := ∏ i ∈ Finset.range j, (m - (i : ℤ))
    have hP0 : (P0 : ℚ) = ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ)) := by
      simp [P0]
    refine ⟨(b : ℤ) * (m - (j : ℤ)) * C + (b : ℤ) ^ j * t * P0 + (p : ℤ) ^ e * t * C, ?_⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    have hre : (b : ℚ) ^ j * (b : ℚ) *
        ((∏ i ∈ Finset.range j, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ))) *
          ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (j : ℚ))) =
        ((b : ℚ) ^ j * ∏ i ∈ Finset.range j, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ))) *
          ((b : ℚ) * ((m : ℚ) - (j : ℚ)) + (p : ℚ) ^ e * (t : ℚ)) := by
      field_simp [hb0]; ring
    rw [hre, hC, ← hP0]
    push_cast; ring

/-- Master `qChoose` theorem: if `p` is prime, `¬ p ∣ b`, `e > v_p(k!)`, and `b · m ≡ a (mod p^e)`,
then `qChoose (a / b) k` is `p`-integral AND reduces modulo `p` to `m.choose k`! -/
theorem qChoose_pInt_and_mod {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ (p ∣ b))
    (k e m : ℕ) (he : (k.factorial).factorization p < e)
    (hm : (b : ZMod (p ^ e)) * (m : ZMod (p ^ e)) = (a : ZMod (p ^ e))) :
    pInt p (qChoose ((a : ℚ) / (b : ℚ)) k) ∧
      qModP p (qChoose ((a : ℚ) / (b : ℚ)) k) = (Nat.choose m k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := Nat.cast_eq_zero.mp h0; subst this; exact hb (dvd_zero p)
  -- Express a - b * m = p^e * t in ℤ
  have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - (b : ℤ) * (m : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm, sub_self]
  rcases hdvd with ⟨t, ht⟩
  have hfrac : (a : ℚ) / (b : ℚ) = (m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) := by
    have hq : (a : ℚ) - (b : ℚ) * (m : ℚ) = (p : ℚ) ^ e * (t : ℚ) := by exact_mod_cast ht
    field_simp [hb0]; linarith
  rcases falling_prod_shift (m : ℤ) t b p e hb0 k with ⟨C, hC⟩
  have hC' : (b : ℚ) ^ k * ∏ i ∈ Finset.range k, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ)) =
      (b : ℚ) ^ k * ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) + (p : ℚ) ^ e * (C : ℚ) := by
    simpa using hC
  -- Factor k! = p^v * u with ¬ p ∣ u
  set v := (k.factorial).factorization p
  have hfv : p ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial p
  set u := k.factorial / p ^ v
  have hfac_eq : k.factorial = p ^ v * u := (Nat.mul_div_cancel' hfv).symm
  have hu : ¬ (p ∣ u) := by
    intro hpu
    have hpow : p ^ (v + 1) ∣ k.factorial := by
      rw [hfac_eq, pow_succ]
      rcases hpu with ⟨w, hw⟩
      exact ⟨w, by rw [hw]; ring⟩
    have hle : v + 1 ≤ v :=
      (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mp hpow
    omega
  have hM_ndvd : ¬ (p ∣ b ^ k * u) := by
    intro h
    rcases hp.dvd_mul.mp h with hbk | hpu
    · exact hb (hp.dvd_of_dvd_pow hbk)
    · exact hu hpu
  -- Compute (b^k * u) * qChoose (a/b) k
  have hmul_eq : ((b ^ k * u : ℕ) : ℚ) * qChoose ((a : ℚ) / (b : ℚ)) k =
      (((b ^ k * u * Nat.choose m k : ℕ) : ℤ) + (p : ℤ) ^ (e - v) * C : ℤ) := by
    have hpv_ne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hu_ne : (u : ℚ) ≠ 0 := by
      intro h0
      have hu0 : u = 0 := Nat.cast_eq_zero.mp h0
      rw [hu0] at hu; exact hu (dvd_zero p)
    have hfall_m : ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) =
        (k.factorial : ℚ) * (Nat.choose m k : ℚ) := by
      have hqm := qChoose_nat m k
      simp only [qChoose] at hqm
      have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hkf] at hqm
      linarith
    have hpe : (p : ℚ) ^ e = (p : ℚ) ^ v * (p : ℚ) ^ (e - v) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt he)]
    simp only [qChoose, hfrac]
    push_cast
    calc
      (b : ℚ) ^ k * (u : ℚ) *
          ((∏ i ∈ Finset.range k, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ))) /
            (k.factorial : ℚ))
        = (u : ℚ) * ((b : ℚ) ^ k *
            ∏ i ∈ Finset.range k, ((m : ℚ) + (p : ℚ) ^ e * (t : ℚ) / (b : ℚ) - (i : ℚ))) /
            ((p : ℚ) ^ v * (u : ℚ)) := by
          rw [hfac_eq]; push_cast; ring
      _ = ((b : ℚ) ^ k * ∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ)) + (p : ℚ) ^ e * (C : ℚ)) /
            (p : ℚ) ^ v := by
          rw [hC']; field_simp [hu_ne]
      _ = ((b : ℚ) ^ k * ((p : ℚ) ^ v * (u : ℚ) * (Nat.choose m k : ℚ)) +
            (p : ℚ) ^ v * (p : ℚ) ^ (e - v) * (C : ℚ)) / (p : ℚ) ^ v := by
          rw [hfall_m, hfac_eq, hpe]; push_cast; rfl
      _ = (b : ℚ) ^ k * (u : ℚ) * (Nat.choose m k : ℚ) + (p : ℚ) ^ (e - v) * (C : ℚ) := by
          field_simp [hpv_ne]
  have hpint : pInt p (qChoose ((a : ℚ) / (b : ℚ)) k) :=
    (pInt_iff_exists_mul hp _).mpr ⟨b ^ k * u, hM_ndvd, _, hmul_eq⟩
  refine ⟨hpint, ?_⟩
  rw [qModP_eq_of_mul hp hM_ndvd hmul_eq]
  have hev : 1 ≤ e - v := by omega
  have hpzero : ((p : ZMod p) ^ (e - v)) = 0 := by
    rw [ZMod.natCast_self, zero_pow (by omega)]
  have hMne : ((b ^ k * u : ℕ) : ZMod p) ≠ 0 :=
    fun h0 => hM_ndvd ((ZMod.natCast_eq_zero_iff (b ^ k * u) p).mp h0)
  push_cast
  rw [hpzero, zero_mul, add_zero]
  calc
    ((b : ZMod p) ^ k * (u : ZMod p) * (Nat.choose m k : ZMod p)) *
        ((b : ZMod p) ^ k * (u : ZMod p))⁻¹
      = (Nat.choose m k : ZMod p) *
          (((b : ZMod p) ^ k * (u : ZMod p)) * ((b : ZMod p) ^ k * (u : ZMod p))⁻¹) := by ring
    _ = (Nat.choose m k : ZMod p) := by
        have hMne' : (b : ZMod p) ^ k * (u : ZMod p) ≠ 0 := by simpa using hMne
        rw [mul_inv_cancel₀ hMne', mul_one]

/-- Existence of a modular lift `m : ℕ` with `b · m ≡ a (mod p^e)` whenever `¬ p ∣ b`. -/
theorem exists_mod_lift {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ (p ∣ b)) (e : ℕ) :
    ∃ m : ℕ, (b : ZMod (p ^ e)) * (m : ZMod (p ^ e)) = (a : ZMod (p ^ e)) := by
  have hcop : Nat.Coprime b (p ^ e) := (hp.coprime_iff_not_dvd.mpr hb).symm.pow_right e
  have hu : IsUnit (b : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime b (p ^ e)).mpr hcop
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨(((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * (a : ZMod (p ^ e))).val, ?_⟩
  have hpos : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  rw [ZMod.natCast_zmod_val, ← hu_eq, ← mul_assoc, Units.mul_inv, one_mul]

/-- `qChoose (a / b) k` is `p`-integral for every prime `p ∤ b` and every `k : ℕ`. -/
theorem qChoose_pInt {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ (p ∣ b)) (k : ℕ) :
    pInt p (qChoose ((a : ℚ) / (b : ℚ)) k) := by
  rcases exists_mod_lift hp a hb ((k.factorial).factorization p + 1) with ⟨m, hm⟩
  exact (qChoose_pInt_and_mod hp a hb k _ m (Nat.lt_succ_self _) hm).1

/-- `u_series (a / b) n` is `p`-integral for every prime `p ∤ b` and every `n : ℕ`. -/
theorem u_series_pInt {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ (p ∣ b)) (n : ℕ) :
    pInt p (u_series ((a : ℚ) / (b : ℚ)) n) := by
  rw [u_series_eq_sum]
  refine pInt_sum hp _ _ fun k _ => ?_
  refine pInt_mul hp (pInt_mul hp (qChoose_pInt hp a hb k) (pInt_natCast hp _)) ?_
  have : (-6 : ℚ) ^ (2 * k - n) = (((-6 : ℤ) ^ (2 * k - n) : ℤ) : ℚ) := by push_cast; rfl
  rw [this]
  exact pInt_intCast hp _

private theorem not_dvd_six_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ (p ∣ 6) := by
  intro h
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6] at h
  rcases hp.dvd_mul.mp h with h2 | h3
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega

theorem a_gf_pInt_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    pInt p (a_gf n) := by
  simpa [a_gf] using u_series_pInt hp (-1) (not_dvd_six_of_prime_gt_three hp hp3) n

theorem c_gf_pInt_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    pInt p (c_gf n) := by
  simpa [c_gf] using u_series_pInt hp (-5) (not_dvd_six_of_prime_gt_three hp hp3) n

/-! ## 5. Exact `2`-Integrality via the Polynomial-in-`s` Transformation Identity -/

/-- Exact polynomial identity in `s`:
`u_series s n = ∑_{k=0}^n C(s, k) (-8)^k C(2s - 2k, n - k)` for ALL `s : ℚ`, `n : ℕ`.
Proved by checking agreement at infinitely many integer points `s = m ≥ n`, where both
sides equal `[X^n](1 - 6X + X²)^m = [X^n]((1 + X)² - 8X)^m`. -/
theorem u_series_eq_two_adic_sum (s : ℚ) (n : ℕ) :
    u_series s n =
      ∑ k ∈ Finset.range (n + 1), qChoose s k * (-8 : ℚ) ^ k * qChoose (2 * s - 2 * (k : ℚ)) (n - k) := by
  let L : ℚ[X] := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
    choosePoly k * C ((Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n))
  let R : ℚ[X] := ∑ k ∈ Finset.range (n + 1),
    choosePoly k * C ((-8 : ℚ) ^ k) * (choosePoly (n - k)).comp (C 2 * X - C (2 * (k : ℚ)))
  have hL_eval : ∀ x : ℚ, L.eval x = u_series x n := by
    intro x
    rw [u_series_eq_sum]
    simp only [L, eval_finsetSum, eval_mul, eval_C, choosePoly_eval, mul_assoc]
  have hR_eval : ∀ x : ℚ, R.eval x =
      ∑ k ∈ Finset.range (n + 1), qChoose x k * (-8 : ℚ) ^ k * qChoose (2 * x - 2 * (k : ℚ)) (n - k) := by
    intro x
    simp only [R, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X, choosePoly_eval]
  -- Show L.eval m = R.eval m for every natural number m ≥ n
  have hagree : ∀ m : ℕ, n ≤ m → L.eval (m : ℚ) = R.eval (m : ℚ) := by
    intro m hm
    rw [hL_eval, hR_eval]
    -- Both sides equal (D_poly ^ m).coeff n!
    have hLHS : u_series (m : ℚ) n = (D_poly ^ m).coeff n := by
      have hD : D_poly ^ m = ∑ k ∈ Finset.range (m + 1), C (Nat.choose m k : ℚ) * P_poly ^ k := by
        rw [D_poly, add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, C_eq_natCast]; ring
      rw [hD, finsetSum_coeff, u_series, U_trunc, finsetSum_coeff]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_mono (Nat.succ_le_succ hm)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [qChoose_nat m k]
      · intro k _ hk
        have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_C_mul, P_poly_pow_coeff_eq_zero hnk, mul_zero]
    have hRHS : (∑ k ∈ Finset.range (n + 1),
        qChoose (m : ℚ) k * (-8 : ℚ) ^ k * qChoose (2 * (m : ℚ) - 2 * (k : ℚ)) (n - k)) =
        (D_poly ^ m).coeff n := by
      have hD2 : D_poly = (-C 8 * X) + (1 + X) ^ 2 := by
        rw [D_poly_eq]; simp only [map_ofNat]; ring
      rw [hD2, add_pow, finsetSum_coeff]
      have hrew : ∑ k ∈ Finset.range (m + 1),
          ((-C (8 : ℚ) * X) ^ k * ((1 + X) ^ 2) ^ (m - k) * (Nat.choose m k : ℚ[X])).coeff n =
          ∑ k ∈ Finset.range (m + 1),
            (C ((Nat.choose m k : ℚ) * (-8 : ℚ) ^ k) * (X ^ k * (1 + X) ^ (2 * m - 2 * k))).coeff n := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h2 : 2 * (m - k) = 2 * m - 2 * k := by omega
        congr 1
        rw [← pow_mul, h2, mul_pow, show (-C (8 : ℚ)) = C (-8 : ℚ) by simp, ← C_pow,
          ← C_eq_natCast, map_mul]
        ring
      rw [hrew]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_mono (Nat.succ_le_succ hm)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkm : k ≤ m := le_trans hkn hm
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hkn, qChoose_nat m k]
        have hcast : 2 * (m : ℚ) - 2 * (k : ℚ) = ((2 * m - 2 * k : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast, qChoose_nat (2 * m - 2 * k) (n - k)]
        -- ((1 + X) ^ M).coeff r = M.choose r
        have h1X : ∀ M r : ℕ, ((1 + X : ℚ[X]) ^ M).coeff r = (Nat.choose M r : ℚ) := by
          intro M r
          rw [add_comm, add_pow, finsetSum_coeff]
          by_cases hrM : r ≤ M
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hne
              rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
            · intro habs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrM)) habs
          · push Not at hrM
            rw [Nat.choose_eq_zero_of_lt hrM, Nat.cast_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : j ≠ r := by have := Finset.mem_range.mp hj; omega
            rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
        rw [h1X (2 * m - 2 * k) (n - k)]
      · intro k _ hk
        have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [hLHS, hRHS]
  -- Two polynomials over ℚ agreeing on {m : ℕ | n ≤ m} are equal
  have hpoly : L = R := by
    by_contra hne
    have hsub_ne : L - R ≠ 0 := sub_ne_zero.mpr hne
    set N0 := (L - R).natDegree + 1 + n
    have hcard_le : (L - R).roots.card ≤ (L - R).natDegree := Polynomial.card_roots' (L - R)
    have hinj : ∀ m ∈ Finset.Ico n (N0 + 1), (m : ℚ) ∈ (L - R).roots := by
      intro m hm
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, eval_sub,
        hagree m (Finset.mem_Ico.mp hm).1, sub_self]
    have hcard_ge : (Finset.Ico n (N0 + 1)).card ≤ (L - R).roots.card := by
      have himg : ((Finset.Ico n (N0 + 1)).image (fun m : ℕ => (m : ℚ))).val ⊆ (L - R).roots := by
        intro q hq
        rw [Finset.mem_val, Finset.mem_image] at hq
        rcases hq with ⟨m, hm, rfl⟩
        exact hinj m hm
      have hnd : ((Finset.Ico n (N0 + 1)).image (fun m : ℕ => (m : ℚ))).val.Nodup :=
        Finset.nodup _
      have hle := Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr himg)
      rw [Finset.card_val, Finset.card_image_of_injective _ Nat.cast_injective] at hle
      exact hle
    rw [Nat.card_Ico] at hcard_ge
    omega
  rw [← hL_eval s, ← hR_eval s, hpoly]

/-- `2`-integrality of `u_series (a / 6) n` for EVERY `a : ℤ` and EVERY `n : ℕ`! -/
theorem u_series_two_int (a : ℤ) (n : ℕ) :
    pInt 2 (u_series ((a : ℚ) / 6) n) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  rw [u_series_eq_two_adic_sum]
  refine pInt_sum hp2 _ _ fun k _ => ?_
  -- Factor 2: qChoose (2*(a/6) - 2k) (n-k) = qChoose ((a - 6k)/3) (n-k), 2-integral since ¬ 2 ∣ 3!
  have hf2 : pInt 2 (qChoose (2 * ((a : ℚ) / 6) - 2 * (k : ℚ)) (n - k)) := by
    have harg : 2 * ((a : ℚ) / 6) - 2 * (k : ℚ) = (((a - 6 * (k : ℤ)) : ℤ) : ℚ) / (3 : ℕ) := by
      push_cast; ring
    rw [harg]
    exact qChoose_pInt hp2 (a - 6 * (k : ℤ)) (by decide) (n - k)
  -- Factor 1: qChoose (a/6) k * (-8)^k is 2-integral since v_2(k!) ≤ k ≤ 2k!
  have hf1 : pInt 2 (qChoose ((a : ℚ) / 6) k * (-8 : ℚ) ^ k) := by
    set v := (k.factorial).factorization 2
    have hv_le : v ≤ k := by simpa using legendre_factorial_le hp2 k
    have hfv : 2 ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial 2
    set u := k.factorial / 2 ^ v
    have hfac_eq : k.factorial = 2 ^ v * u := (Nat.mul_div_cancel' hfv).symm
    have hu : ¬ (2 ∣ u) := by
      intro h2u
      have hpow : 2 ^ (v + 1) ∣ k.factorial := by
        rw [hfac_eq, pow_succ]
        rcases h2u with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩
      have hle := (hp2.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mp hpow
      omega
    have hM_ndvd : ¬ (2 ∣ 3 ^ k * u) := by
      intro h
      rcases hp2.dvd_mul.mp h with h3 | h2u
      · exact (by decide : ¬ (2 ∣ 3)) (hp2.dvd_of_dvd_pow h3)
      · exact hu h2u
    rw [pInt_iff_exists_mul hp2]
    refine ⟨3 ^ k * u, hM_ndvd,
      (-1 : ℤ) ^ k * 2 ^ (2 * k - v) * ∏ i ∈ Finset.range k, (a - 6 * (i : ℤ)), ?_⟩
    have hprod_eq : (6 : ℚ) ^ k * ∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ)) =
        ∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ)) := by
      have h6k : (6 : ℚ) ^ k = ∏ _i ∈ Finset.range k, (6 : ℚ) := by simp
      rw [h6k, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by ring
    have h2v : (2 : ℚ) ^ (2 * k) = (2 : ℚ) ^ v * (2 : ℚ) ^ (2 * k - v) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h6 : (6 : ℚ) ^ k = (2 : ℚ) ^ k * (3 : ℚ) ^ k := by rw [← mul_pow]; norm_num
    have hm8 : (-8 : ℚ) ^ k = (-1 : ℚ) ^ k * (2 : ℚ) ^ k * (2 : ℚ) ^ (2 * k) := by
      rw [mul_assoc, ← pow_add, show k + 2 * k = 3 * k by omega, pow_mul, ← mul_pow]; norm_num
    have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
    have h3ne : (3 : ℚ) ^ k ≠ 0 := by positivity
    have h2vne : (2 : ℚ) ^ v ≠ 0 := by positivity
    have hune : (u : ℚ) ≠ 0 := by
      intro h0
      have hu0 : u = 0 := Nat.cast_eq_zero.mp h0
      rw [hu0] at hu; exact hu (dvd_zero 2)
    simp only [qChoose]
    push_cast
    calc
      (3 : ℚ) ^ k * (u : ℚ) *
          ((∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ))) / (k.factorial : ℚ) * (-8 : ℚ) ^ k)
        = (3 : ℚ) ^ k * (u : ℚ) *
            (((6 : ℚ) ^ k * ∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ))) /
              ((6 : ℚ) ^ k * ((2 : ℚ) ^ v * (u : ℚ))) * (-8 : ℚ) ^ k) := by
          rw [hfac_eq]; push_cast; field_simp [h3ne, h2ne, h2vne, hune]
      _ = (3 : ℚ) ^ k * (u : ℚ) *
            ((∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ))) /
              ((2 : ℚ) ^ k * (3 : ℚ) ^ k * ((2 : ℚ) ^ v * (u : ℚ))) *
              ((-1 : ℚ) ^ k * (2 : ℚ) ^ k * ((2 : ℚ) ^ v * (2 : ℚ) ^ (2 * k - v)))) := by
          rw [hprod_eq, h6, hm8, h2v]
      _ = (-1 : ℚ) ^ k * (2 : ℚ) ^ (2 * k - v) *
            ∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ)) := by
          field_simp [h3ne, h2ne, h2vne, hune]
  exact pInt_mul hp2 hf1 hf2

theorem a_gf_two_int (n : ℕ) : pInt 2 (a_gf n) := by
  simpa [a_gf] using u_series_two_int (-1) n

theorem c_gf_two_int (n : ℕ) : pInt 2 (c_gf n) := by
  simpa [c_gf] using u_series_two_int (-5) n

/-! ## 6. Exact `3`-Adic Denominator Bound and `A_seq n ∈ ℤ[1/3]` -/

/-- For every `a : ℤ` and every `n : ℕ`, `3 ^ ((3 * n) / 4) * u_series (a / 6) n` is `3`-integral! -/
theorem u_series_three_adic_bound (a : ℤ) (n : ℕ) :
    pInt 3 ((3 : ℚ) ^ ((3 * n) / 4) * u_series ((a : ℚ) / 6) n) := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  rw [u_series_eq_sum, Finset.mul_sum]
  refine pInt_sum hp3 _ _ fun k hk => ?_
  have hk_range : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have h2k : n ≤ 2 * k := (Finset.mem_filter.mp hk).2
  set v := (k.factorial).factorization 3
  have hv_le : 2 * v ≤ k := by simpa using legendre_factorial_le hp3 k
  -- Key exponent inequality: (3 * n) / 4 + (2 * k - n) ≥ k + v!
  have hexp_ge : k + v ≤ (3 * n) / 4 + (2 * k - n) := by omega
  have hfv : 3 ^ v ∣ k.factorial := Nat.ordProj_dvd k.factorial 3
  set u := k.factorial / 3 ^ v
  have hfac_eq : k.factorial = 3 ^ v * u := (Nat.mul_div_cancel' hfv).symm
  have hu : ¬ (3 ∣ u) := by
    intro h3u
    have hpow : 3 ^ (v + 1) ∣ k.factorial := by
      rw [hfac_eq, pow_succ]
      rcases h3u with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩
    have hle := (hp3.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mp hpow
    omega
  have hM_ndvd : ¬ (3 ∣ 2 ^ k * u) := by
    intro h
    rcases hp3.dvd_mul.mp h with h2 | h3u
    · exact (by decide : ¬ (3 ∣ 2)) (hp3.dvd_of_dvd_pow h2)
    · exact hu h3u
  rw [pInt_iff_exists_mul hp3]
  refine ⟨2 ^ k * u, hM_ndvd,
    (3 : ℤ) ^ ((3 * n) / 4 + (2 * k - n) - (k + v)) *
      (2 : ℤ) ^ (2 * k - n) * (-1 : ℤ) ^ (2 * k - n) *
      (Nat.choose k (n - k) : ℤ) * ∏ i ∈ Finset.range k, (a - 6 * (i : ℤ)), ?_⟩
  have hprod_eq : (6 : ℚ) ^ k * ∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ)) =
      ∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ)) := by
    have h6k : (6 : ℚ) ^ k = ∏ _i ∈ Finset.range k, (6 : ℚ) := by simp
    rw [h6k, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h6 : (6 : ℚ) ^ k = (2 : ℚ) ^ k * (3 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  have hm6 : (-6 : ℚ) ^ (2 * k - n) =
      (-1 : ℚ) ^ (2 * k - n) * (2 : ℚ) ^ (2 * k - n) * (3 : ℚ) ^ (2 * k - n) := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h3split : (3 : ℚ) ^ ((3 * n) / 4) * (3 : ℚ) ^ (2 * k - n) =
      ((3 : ℚ) ^ k * (3 : ℚ) ^ v) * (3 : ℚ) ^ ((3 * n) / 4 + (2 * k - n) - (k + v)) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_cancel' hexp_ge]
  have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h3kne : (3 : ℚ) ^ k ≠ 0 := by positivity
  have h3vne : (3 : ℚ) ^ v ≠ 0 := by positivity
  have hune : (u : ℚ) ≠ 0 := by
    intro h0
    have hu0 : u = 0 := Nat.cast_eq_zero.mp h0
    rw [hu0] at hu; exact hu (dvd_zero 3)
  simp only [qChoose]
  push_cast
  calc
    (2 : ℚ) ^ k * (u : ℚ) *
        ((3 : ℚ) ^ ((3 * n) / 4) *
          ((∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ))) / (k.factorial : ℚ) *
            (Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n)))
      = (2 : ℚ) ^ k * (u : ℚ) *
          ((3 : ℚ) ^ ((3 * n) / 4) *
            (((6 : ℚ) ^ k * ∏ i ∈ Finset.range k, ((a : ℚ) / 6 - (i : ℚ))) /
              ((6 : ℚ) ^ k * ((3 : ℚ) ^ v * (u : ℚ))) *
              (Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n))) := by
        rw [hfac_eq]; push_cast; field_simp [h2ne, h3kne, h3vne, hune]
    _ = ((3 : ℚ) ^ ((3 * n) / 4) * (3 : ℚ) ^ (2 * k - n)) / ((3 : ℚ) ^ k * (3 : ℚ) ^ v) *
          ((2 : ℚ) ^ (2 * k - n) * (-1 : ℚ) ^ (2 * k - n) * (Nat.choose k (n - k) : ℚ) *
            ∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ))) := by
        rw [hprod_eq, h6, hm6]; field_simp [h2ne, h3kne, h3vne, hune]
    _ = (3 : ℚ) ^ ((3 * n) / 4 + (2 * k - n) - (k + v)) *
          (2 : ℚ) ^ (2 * k - n) * (-1 : ℚ) ^ (2 * k - n) * (Nat.choose k (n - k) : ℚ) *
          ∏ i ∈ Finset.range k, ((a : ℚ) - 6 * (i : ℚ)) := by
        rw [h3split]; field_simp [h3kne, h3vne]

/-- Exact integrality of `3 ^ ((3 * n) / 4) * u_series (a / 6) n` for ALL `n : ℕ` (at EVERY prime)! -/
theorem u_series_cleared_by_pow_three (a : ℤ) (n : ℕ) :
    ∃ z : ℤ, (3 : ℚ) ^ ((3 * n) / 4) * u_series ((a : ℚ) / 6) n = (z : ℚ) := by
  set q : ℚ := (3 : ℚ) ^ ((3 * n) / 4) * u_series ((a : ℚ) / 6) n
  have hden1 : q.den = 1 := by
    by_contra hne
    have hgt1 : 1 < q.den := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero q.den_nz) (Ne.symm hne)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpint : pInt p q := by
      by_cases hp2 : p = 2
      · subst hp2
        exact pInt_mul hp (by simpa using pInt_natCast hp (3 ^ ((3 * n) / 4))) (u_series_two_int a n)
      · by_cases hp3 : p = 3
        · subst hp3; exact u_series_three_adic_bound a n
        · have hp3_gt : 3 < p := by have := hp.two_le; omega
          exact pInt_mul hp (by simpa using pInt_natCast hp (3 ^ ((3 * n) / 4)))
            (u_series_pInt hp a (not_dvd_six_of_prime_gt_three hp hp3_gt) n)
    exact hpint hpd
  refine ⟨q.num, ?_⟩
  have h := Rat.mul_den_eq_num q
  rw [hden1, Nat.cast_one, mul_one] at h
  exact h

/-- **Main Theorem (`A_n ∈ ℤ[1/3]` with explicit `3`-adic bound):**
For EVERY `n : ℕ`, `3 ^ ((3 * n) / 4) * A_seq n` is an integer, hence `(A_seq n).den ∣ 3 ^ ((3 * n) / 4)`. -/
theorem A_seq_cleared_by_pow_three (n : ℕ) :
    ∃ z : ℤ, (3 : ℚ) ^ ((3 * n) / 4) * A_seq n = (z : ℚ) := by
  rw [← a_gf_eq_A_seq n]
  simpa [a_gf] using u_series_cleared_by_pow_three (-1) n

theorem A_seq_den_dvd_pow_three (n : ℕ) :
    (A_seq n).den ∣ 3 ^ ((3 * n) / 4) := by
  rcases A_seq_cleared_by_pow_three n with ⟨z, hz⟩
  have hqeq : ((3 ^ ((3 * n) / 4) : ℕ) : ℤ) * (A_seq n).num = z * ((A_seq n).den : ℤ) := by
    have h1 : (3 : ℚ) ^ ((3 * n) / 4) * ((A_seq n).num : ℚ) = (z : ℚ) * ((A_seq n).den : ℚ) := by
      calc
        (3 : ℚ) ^ ((3 * n) / 4) * ((A_seq n).num : ℚ)
          = (3 : ℚ) ^ ((3 * n) / 4) * (A_seq n * ((A_seq n).den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((3 : ℚ) ^ ((3 * n) / 4) * A_seq n) * ((A_seq n).den : ℚ) := by ring
        _ = (z : ℚ) * ((A_seq n).den : ℚ) := by rw [hz]
    exact_mod_cast h1
  have hdvd_z : ((A_seq n).den : ℤ) ∣ ((3 ^ ((3 * n) / 4) : ℕ) : ℤ) * (A_seq n).num :=
    ⟨z, by linarith⟩
  have hdvd_nat : (A_seq n).den ∣ 3 ^ ((3 * n) / 4) * (A_seq n).num.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_z
  exact (A_seq n).reduced.symm.dvd_of_dvd_mul_right hdvd_nat

theorem c_gf_cleared_by_pow_three (n : ℕ) :
    ∃ z : ℤ, (3 : ℚ) ^ ((3 * n) / 4) * c_gf n = (z : ℚ) := by
  simpa [c_gf] using u_series_cleared_by_pow_three (-5) n

/-! ## 7. Frobenius Mod-`p` Screening for ALL Primes `p > 3` -/

/-- General Frobenius vanishing theorem in `(ZMod p)[X]`:
if `p` is prime, `p ∤ b`, `r < p` satisfies `b · r ≡ a (mod p)`, and `2 * r < n % p`,
then `u_series (a / b) n ≡ 0 (mod p)`. -/
theorem u_series_qModP_eq_zero_of_mod_gt {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℕ} (hb : ¬ (p ∣ b))
    (r : ℕ) (hr : r < p) (hbr : (b : ZMod p) * (r : ZMod p) = (a : ZMod p))
    (n : ℕ) (hmod : 2 * r < n % p) :
    qModP p (u_series ((a : ℚ) / (b : ℚ)) n) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set e := (n.factorial).factorization p + 1
  obtain ⟨m, hm⟩ := exists_mod_lift hp a hb e
  -- Step 1: Identify m % p = r
  have hm_mod : m % p = r := by
    have he1 : 1 ≤ e := Nat.succ_pos _
    have hpdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hcast := congr_arg (ZMod.castHom hpdvd (ZMod p)) hm
    simp only [map_mul, map_natCast, map_intCast] at hcast
    have hbne : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
    have hmr : (m : ZMod p) = (r : ZMod p) := mul_left_cancel₀ hbne (hcast.trans hbr.symm)
    have h1 : ((m % p : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [ZMod.natCast_mod, hmr]
    have hval := congr_arg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt m hp.pos), ZMod.val_natCast_of_lt hr] at hval
    exact hval
  -- Step 2: Identify qModP p (u_series (a/b) n) = ((1 - 6X + X² : (ZMod p)[X])^m).coeff n
  let Dp : (ZMod p)[X] := 1 - C 6 * X + X ^ 2
  let Pp : (ZMod p)[X] := -C 6 * X + X ^ 2
  have hDp_eq : Dp = Pp + 1 := by simp only [Dp, Pp]; ring
  have hPp_mul : Pp = X * (X - C 6) := by simp only [Pp]; ring
  have hPp_pow_coeff : ∀ k : ℕ, (Pp ^ k).coeff n =
      if k ≤ n ∧ n ≤ 2 * k then (Nat.choose k (n - k) : ZMod p) * (-6 : ZMod p) ^ (2 * k - n) else 0 := by
    intro k
    have hbin : (X - C (6 : ZMod p)) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          C ((Nat.choose k j : ZMod p) * (-6 : ZMod p) ^ (k - j)) * X ^ j := by
      have h1 : X - C (6 : ZMod p) = X + C (-6 : ZMod p) := by simp [sub_eq_add_neg]
      rw [h1, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_pow, ← C_eq_natCast, map_mul]; ring
    rw [hPp_mul, mul_pow, hbin, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · rw [finsetSum_coeff, Finset.sum_eq_single (n - k)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        have : k - (n - k) = 2 * k - n := by omega
        rw [this]
      · intro j _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    · rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ n - k := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
    · omega
    · rfl
  have hqmod_eq : qModP p (u_series ((a : ℚ) / (b : ℚ)) n) = (Dp ^ m).coeff n := by
    rw [u_series_eq_sum]
    rw [qModP_sum hp _ _ fun k _ => by
      refine pInt_mul hp (pInt_mul hp (qChoose_pInt hp a hb k) (pInt_natCast hp _)) ?_
      have : (-6 : ℚ) ^ (2 * k - n) = (((-6 : ℤ) ^ (2 * k - n) : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact pInt_intCast hp _]
    have hterm_eq : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
        qModP p (qChoose ((a : ℚ) / (b : ℚ)) k * (Nat.choose k (n - k) : ℚ) * (-6 : ℚ) ^ (2 * k - n)) =
          (Nat.choose m k : ZMod p) * (Nat.choose k (n - k) : ZMod p) * (-6 : ZMod p) ^ (2 * k - n) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hke : (k.factorial).factorization p < e := by
        have hdvd : k.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hkn
        have hle := Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero n)
          |>.mpr hdvd p
        omega
      have hqch := qChoose_pInt_and_mod hp a hb k e m hke hm
      have hp6 : pInt p ((-6 : ℚ) ^ (2 * k - n)) := by
        have : (-6 : ℚ) ^ (2 * k - n) = (((-6 : ℤ) ^ (2 * k - n) : ℤ) : ℚ) := by push_cast; rfl
        rw [this]; exact pInt_intCast hp _
      rw [qModP_mul hp (pInt_mul hp hqch.1 (pInt_natCast hp _)) hp6,
        qModP_mul hp hqch.1 (pInt_natCast hp _), hqch.2, qModP_natCast hp]
      have h6mod : qModP p ((-6 : ℚ) ^ (2 * k - n)) = (-6 : ZMod p) ^ (2 * k - n) := by
        have : (-6 : ℚ) ^ (2 * k - n) = (((-6 : ℤ) ^ (2 * k - n) : ℤ) : ℚ) := by push_cast; rfl
        rw [this, qModP_intCast hp]; push_cast; rfl
      rw [h6mod]
    rw [Finset.sum_congr rfl hterm_eq]
    -- Compare against (Dp ^ m).coeff n = ∑_{k=0}^m m.choose k * (Pp^k).coeff n
    rw [hDp_eq, add_pow, finsetSum_coeff]
    have hDsum : ∑ k ∈ Finset.range (m + 1), (Pp ^ k * 1 ^ (m - k) * (Nat.choose m k : (ZMod p)[X])).coeff n =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, Polynomial.coeff_C_mul]
    rw [hDsum]
    have hsub1 : (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k) ⊆ Finset.range (max m n + 1) := by
      intro k hk
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega)
    have hsub2 : Finset.range (m + 1) ⊆ Finset.range (max m n + 1) :=
      Finset.range_mono (by omega)
    have hlhs_congr : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
        (Nat.choose m k : ZMod p) * (Nat.choose k (n - k) : ZMod p) * (-6 : ZMod p) ^ (2 * k - n) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
          (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have h2k : n ≤ 2 * k := (Finset.mem_filter.mp hk).2
      rw [hPp_pow_coeff k, if_pos ⟨hkn, h2k⟩]; ring
    rw [hlhs_congr]
    have h1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => n ≤ 2 * k),
        (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n =
        ∑ k ∈ Finset.range (max m n + 1), (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n := by
      refine Finset.sum_subset hsub1 fun k _ hnot => ?_
      have hfail : ¬ (k ≤ n ∧ n ≤ 2 * k) := by
        intro ⟨h1, h2⟩
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩)
      rw [hPp_pow_coeff k, if_neg hfail, mul_zero]
    have h2 : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n =
        ∑ k ∈ Finset.range (max m n + 1), (Nat.choose m k : ZMod p) * (Pp ^ k).coeff n := by
      refine Finset.sum_subset hsub2 fun k _ hnot => ?_
      have hmk : m < k := by simp only [Finset.mem_range] at hnot; omega
      rw [Nat.choose_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul]
    exact h1.trans h2.symm
  rw [hqmod_eq]
  -- Step 3: Frobenius factorization Dp ^ m = Dp ^ r * expand (ZMod p) p (Dp ^ (m / p))!
  have hFrob : Dp ^ p = Polynomial.expand (ZMod p) p Dp := by
    have hexp : Polynomial.expand (ZMod p) p Dp = 1 - C (6 : ZMod p) * X ^ p + (X ^ 2) ^ p := by
      simp only [Dp, map_add, map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X,
        map_pow]
      ring
    rw [hexp]
    have h1 : Dp ^ p = (1 - C (6 : ZMod p) * X) ^ p + (X ^ 2) ^ p := by
      simp only [Dp]
      exact add_pow_char (1 - C (6 : ZMod p) * X) (X ^ 2) p
    have h2 : (1 - C (6 : ZMod p) * X) ^ p = 1 - C (6 : ZMod p) * X ^ p := by
      rw [sub_eq_add_neg, add_pow_char, one_pow, show (- (C (6 : ZMod p) * X)) = C (-6 : ZMod p) * X by simp,
        mul_pow, ← C_pow, ZMod.pow_card (-6 : ZMod p), map_neg, map_ofNat]
      ring
    rw [h1, h2]
  have hm_split : m = r + p * (m / p) := by
    rw [← hm_mod]; exact (Nat.mod_add_div m p).symm
  have hDp_m : Dp ^ m = Dp ^ r * Polynomial.expand (ZMod p) p (Dp ^ (m / p)) := by
    calc
      Dp ^ m = Dp ^ (r + p * (m / p)) := by rw [← hm_split]
      _ = Dp ^ r * (Dp ^ p) ^ (m / p) := by rw [pow_add, pow_mul]
      _ = Dp ^ r * (Polynomial.expand (ZMod p) p Dp) ^ (m / p) := by rw [hFrob]
      _ = Dp ^ r * Polynomial.expand (ZMod p) p (Dp ^ (m / p)) := by rw [map_pow]
  rw [hDp_m, Polynomial.coeff_mul]
  -- Every antidiagonal term (i, j) with i + j = n vanishes!
  have hdeg_Dp : Dp.natDegree ≤ 2 := by
    simp only [Dp]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp
    · exact Polynomial.natDegree_X_pow_le 2
  have hdeg_r : (Dp ^ r).natDegree ≤ 2 * r :=
    le_trans (Polynomial.natDegree_pow_le) (by nlinarith)
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  by_cases hpd : p ∣ ij.2
  · rcases hpd with ⟨t, ht⟩
    have himod : ij.1 % p = n % p := by
      rw [← hsum_ij, ht, Nat.add_mul_mod_self_left]
    have hi_gt : 2 * r < ij.1 := lt_of_lt_of_le (by omega) (Nat.mod_le ij.1 p)
    have hcoeff0 : (Dp ^ r).coeff ij.1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_r hi_gt)
    rw [hcoeff0, zero_mul]
  · rw [Polynomial.coeff_expand hp.pos, if_neg hpd, mul_zero]

/-- **Frobenius screening Case 1 (`p ≡ 5 mod 6`):**
for every prime `p ≡ 5 (mod 6)` and every `h ≥ 1`, `c_{h*p - 1} ≡ 0 (mod p)`. -/
theorem c_gf_qModP_eq_zero_of_mod6_eq5 {p : ℕ} (hp : p.Prime) (hp5 : p % 6 = 5)
    {h : ℕ} (hh : 1 ≤ h) :
    qModP p (c_gf (h * p - 1)) = 0 := by
  have hp5_ge : 5 ≤ p := by have := hp.two_le; omega
  have h6 : ¬ (p ∣ 6) := not_dvd_six_of_prime_gt_three hp (by omega)
  set r := (p - 5) / 6
  have hr_lt : r < p := by omega
  have h6r : 6 * r + 5 = p := by omega
  have hbr : ((6 : ℕ) : ZMod p) * (r : ZMod p) = ((-5 : ℤ) : ZMod p) := by
    have hz : (6 * r + 5 : ℤ) = (p : ℤ) := by exact_mod_cast h6r
    have hmod := congr_arg (fun x : ℤ => (x : ZMod p)) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_self] at hmod
    have hneg : ((-5 : ℤ) : ZMod p) = -(5 : ZMod p) := by simp
    rw [hneg]
    exact eq_neg_of_add_eq_zero_left (by simpa using hmod)
  have hmod_val : (h * p - 1) % p = p - 1 := by
    have h1 : h * p - 1 = (p - 1) + (h - 1) * p := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      zify [hh, hp1, show 1 ≤ h * p by nlinarith]
      ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2r : 2 * r < (h * p - 1) % p := by omega
  simpa [c_gf] using u_series_qModP_eq_zero_of_mod_gt hp (-5) h6 r hr_lt hbr (h * p - 1) h2r

/-- **Frobenius screening Case 2 (`p ≡ 1 mod 6`):**
for every prime `p ≡ 1 (mod 6)`, `h ≥ 1`, `h * p ≤ n`, and `n % p > (p - 1) / 3`,
`a_{n - h*p} ≡ 0 (mod p)`. -/
theorem a_gf_qModP_eq_zero_of_mod6_eq1 {p : ℕ} (hp : p.Prime) (hp1 : p % 6 = 1)
    {n h : ℕ} (hhp : h * p ≤ n) (hwin : (p - 1) / 3 < n % p) :
    qModP p (a_gf (n - h * p)) = 0 := by
  have hp7_ge : 7 ≤ p := by have := hp.two_le; omega
  have h6 : ¬ (p ∣ 6) := by
    intro hd; have := Nat.le_of_dvd (by decide) hd; omega
  set r := (p - 1) / 6
  have hr_lt : r < p := by omega
  have h6r : 6 * r + 1 = p := by omega
  have hbr : ((6 : ℕ) : ZMod p) * (r : ZMod p) = ((-1 : ℤ) : ZMod p) := by
    have hz : (6 * r + 1 : ℤ) = (p : ℤ) := by exact_mod_cast h6r
    have hmod := congr_arg (fun x : ℤ => (x : ZMod p)) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_one, ZMod.natCast_self] at hmod
    have hneg : ((-1 : ℤ) : ZMod p) = -(1 : ZMod p) := by simp
    rw [hneg]
    exact eq_neg_of_add_eq_zero_left (by simpa using hmod)
  have hmod_eq : (n - h * p) % p = n % p := by
    have hadd : (n - h * p) + h * p = n := Nat.sub_add_cancel hhp
    conv_rhs => rw [← hadd]
    rw [Nat.add_mul_mod_self_right]
  have h2r : 2 * r < (n - h * p) % p := by omega
  simpa [a_gf] using u_series_qModP_eq_zero_of_mod_gt hp (-1) h6 r hr_lt hbr (n - h * p) h2r

/-- **Master All-`n` Large-Prime Screening Theorem:**
For every `n : ℕ` and every prime `p > 3` with `√n < p ≤ n` (i.e. `p ≤ n` and `n < p * p`),
if `p ∣ (B_seq n).den`, then `p ≡ 1 (mod 6)` AND `n % p ≤ (p - 1) / 3`. -/
theorem B_seq_large_prime_screen {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (_hpn : p ≤ n) (hsq : n < p * p) (hdvd : p ∣ (B_seq n).den) :
    p % 6 = 1 ∧ n % p ≤ (p - 1) / 3 := by
  by_contra hnot
  have hpint : pInt p (B_seq n) := by
    rw [← b_conv_eq_B_seq n, b_conv]
    refine pInt_mul hp (pInt_intCast hp (-2)) ?_
    refine pInt_sum hp _ _ fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    by_cases hpj : p ∣ j
    · rcases hpj with ⟨h, rfl⟩
      have hh1 : 1 ≤ h :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hj1; omega)
      have hndvd_h : ¬ (p ∣ h) := by
        intro hph
        have hle : p * p ≤ p * h := Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega) hph)
        omega
      -- Since p is prime and p > 3, either p % 6 = 5 or p % 6 = 1!
      have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
        have h2 : ¬ (2 ∣ p) := by
          intro h2p
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
          omega
        have h3 : ¬ (3 ∣ p) := by
          intro h3p
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
          omega
        omega
      have hsplit : a_gf (n - p * h) * c_gf (p * h - 1) / ((p * h : ℕ) : ℚ) =
          (a_gf (n - p * h) * (c_gf (p * h - 1) / (p : ℚ))) / (h : ℚ) := by
        push_cast; ring
      have hsplit2 : a_gf (n - p * h) * c_gf (p * h - 1) / ((p * h : ℕ) : ℚ) =
          ((a_gf (n - p * h) / (p : ℚ)) * c_gf (p * h - 1)) / (h : ℚ) := by
        push_cast; ring
      rcases hmod6 with hp1 | hp5
      · have hwin : (p - 1) / 3 < n % p := by
          by_contra hle; exact hnot ⟨hp1, not_lt.mp hle⟩
        have ha0 : qModP p (a_gf (n - p * h)) = 0 := by
          rw [mul_comm]
          exact a_gf_qModP_eq_zero_of_mod6_eq1 hp hp1 (by rw [mul_comm]; exact hjn) hwin
        rw [hsplit2]
        exact pInt_div_nat hp
          (pInt_mul hp (pInt_div_prime_of_qModP_zero hp (a_gf_pInt_gt_three hp hp3 _) ha0)
            (c_gf_pInt_gt_three hp hp3 _)) hndvd_h
      · have hc0 : qModP p (c_gf (p * h - 1)) = 0 := by
          rw [mul_comm]
          exact c_gf_qModP_eq_zero_of_mod6_eq5 hp hp5 hh1
        rw [hsplit]
        exact pInt_div_nat hp
          (pInt_mul hp (a_gf_pInt_gt_three hp hp3 _)
            (pInt_div_prime_of_qModP_zero hp (c_gf_pInt_gt_three hp hp3 _) hc0)) hndvd_h
    · exact pInt_div_nat hp
        (pInt_mul hp (a_gf_pInt_gt_three hp hp3 _) (c_gf_pInt_gt_three hp hp3 _)) hpj
  exact hpint hdvd

/-! ## 8. Explicit All-`n` Screened Clearing Multiplier `w3DenBound n` -/

/-- The explicit all-`n` screened denominator multiplier:
`w3DenBound n = 3^⌊3n/4⌋ · ∏_{p ∈ S(n)} p^{⌊log_p n⌋}`,
where `S(n)` consists of primes `p ≤ n` that are either small (`p ≤ 3` or `p² ≤ n`)
or large screened split primes (`p ≡ 1 (mod 6)` and `n % p ≤ (p - 1) / 3`). -/
def w3PrimeSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ (p ≤ 3 ∨ p * p ≤ n ∨ (p % 6 = 1 ∧ n % p ≤ (p - 1) / 3))

def w3DenBound (n : ℕ) : ℕ :=
  3 ^ ((3 * n) / 4) * ∏ p ∈ w3PrimeSet n, p ^ (Nat.log p n)

theorem w3DenBound_pos (n : ℕ) : 0 < w3DenBound n := by
  unfold w3DenBound
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun p hp => ?_)
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact pow_pos hpr.pos _

/-- For every prime `p ≠ 3` and every `n ≥ 1`, `p ^ (Nat.log p n) * B_seq n` is `p`-integral! -/
theorem B_seq_pow_log_pInt {n p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    pInt p ((p : ℚ) ^ (Nat.log p n) * B_seq n) := by
  rw [← b_conv_eq_B_seq n, b_conv]
  have hrew : (p : ℚ) ^ (Nat.log p n) * (-2 * ∑ j ∈ Finset.Icc 1 n, a_gf (n - j) * c_gf (j - 1) / (j : ℚ)) =
      (-2 : ℚ) * ∑ j ∈ Finset.Icc 1 n, a_gf (n - j) * c_gf (j - 1) * ((p : ℚ) ^ (Nat.log p n) / (j : ℚ)) := by
    rw [← mul_assoc, mul_comm ((p : ℚ) ^ _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine pInt_mul hp (pInt_intCast hp (-2)) (pInt_sum hp _ _ fun j hj => ?_)
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  have hj0 : j ≠ 0 := by omega
  have ha : pInt p (a_gf (n - j)) := by
    by_cases hp2 : p = 2
    · subst hp2; exact a_gf_two_int _
    · exact a_gf_pInt_gt_three hp (by have := hp.two_le; omega) _
  have hc : pInt p (c_gf (j - 1)) := by
    by_cases hp2 : p = 2
    · subst hp2; exact c_gf_two_int _
    · exact c_gf_pInt_gt_three hp (by have := hp.two_le; omega) _
  -- Write j = p^v * u with ¬ p ∣ u and v ≤ Nat.log p n
  set v := j.factorization p
  have hfv : p ^ v ∣ j := Nat.ordProj_dvd j p
  set u := j / p ^ v
  have hj_eq : j = p ^ v * u := (Nat.mul_div_cancel' hfv).symm
  have hu : ¬ (p ∣ u) := by
    intro hpu
    have hpow : p ^ (v + 1) ∣ j := by
      rw [hj_eq, pow_succ]; rcases hpu with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hj0).mp hpow
    omega
  have hv_le : v ≤ Nat.log p n := by
    have hpow_le : p ^ v ≤ n := le_trans (Nat.le_of_dvd (by omega) hfv) hjn
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpow_le
  have hdiv : (p : ℚ) ^ (Nat.log p n) / (j : ℚ) =
      ((p ^ (Nat.log p n - v) : ℕ) : ℚ) / (u : ℚ) := by
    have hpv_ne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hune : (u : ℚ) ≠ 0 := by
      intro h0
      have hu0 : u = 0 := Nat.cast_eq_zero.mp h0
      rw [hu0] at hu; exact hu (dvd_zero p)
    have hsplit : (p : ℚ) ^ (Nat.log p n) = (p : ℚ) ^ v * (p : ℚ) ^ (Nat.log p n - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hv_le]
    rw [hj_eq, hsplit]; push_cast; field_simp [hpv_ne, hune]
  rw [hdiv]
  exact pInt_mul hp (pInt_mul hp ha hc) (pInt_div_nat hp (pInt_natCast hp _) hu)

/-- For `p = 3`, `3 ^ ((3 * n) / 4 + Nat.log 3 n) * B_seq n` is `3`-integral! -/
theorem B_seq_three_adic_bound (n : ℕ) :
    pInt 3 ((3 : ℚ) ^ ((3 * n) / 4 + Nat.log 3 n) * B_seq n) := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  rw [← b_conv_eq_B_seq n, b_conv]
  have hrew : (3 : ℚ) ^ ((3 * n) / 4 + Nat.log 3 n) *
      (-2 * ∑ j ∈ Finset.Icc 1 n, a_gf (n - j) * c_gf (j - 1) / (j : ℚ)) =
      (-2 : ℚ) * ∑ j ∈ Finset.Icc 1 n,
        ((3 : ℚ) ^ ((3 * (n - j)) / 4) * a_gf (n - j)) *
        ((3 : ℚ) ^ ((3 * (j - 1)) / 4) * c_gf (j - 1)) *
        ((3 : ℚ) ^ ((3 * n) / 4 - (3 * (n - j)) / 4 - (3 * (j - 1)) / 4)) *
        ((3 : ℚ) ^ (Nat.log 3 n) / (j : ℚ)) := by
    rw [← mul_assoc, mul_comm ((3 : ℚ) ^ _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
    have hle : (3 * (n - j)) / 4 + (3 * (j - 1)) / 4 ≤ (3 * n) / 4 := by omega
    have hpow : (3 : ℚ) ^ ((3 * n) / 4) =
        (3 : ℚ) ^ ((3 * (n - j)) / 4) * (3 : ℚ) ^ ((3 * (j - 1)) / 4) *
          (3 : ℚ) ^ ((3 * n) / 4 - (3 * (n - j)) / 4 - (3 * (j - 1)) / 4) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [pow_add, hpow]; ring
  rw [hrew]
  refine pInt_mul hp3 (pInt_intCast hp3 (-2)) (pInt_sum hp3 _ _ fun j hj => ?_)
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  have hj0 : j ≠ 0 := by omega
  rcases A_seq_cleared_by_pow_three (n - j) with ⟨zA, hzA⟩
  rcases c_gf_cleared_by_pow_three (j - 1) with ⟨zC, hzC⟩
  rw [← a_gf_eq_A_seq (n - j)] at hzA
  have ha3 : pInt 3 ((3 : ℚ) ^ ((3 * (n - j)) / 4) * a_gf (n - j)) := by
    rw [hzA]; exact pInt_intCast hp3 zA
  have hc3 : pInt 3 ((3 : ℚ) ^ ((3 * (j - 1)) / 4) * c_gf (j - 1)) := by
    rw [hzC]; exact pInt_intCast hp3 zC
  set v := j.factorization 3
  have hfv : 3 ^ v ∣ j := Nat.ordProj_dvd j 3
  set u := j / 3 ^ v
  have hj_eq : j = 3 ^ v * u := (Nat.mul_div_cancel' hfv).symm
  have hu : ¬ (3 ∣ u) := by
    intro h3u
    have hpow : 3 ^ (v + 1) ∣ j := by
      rw [hj_eq, pow_succ]; rcases h3u with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩
    have hle := (hp3.pow_dvd_iff_le_factorization hj0).mp hpow
    omega
  have hv_le : v ≤ Nat.log 3 n := by
    have hpow_le : 3 ^ v ≤ n := le_trans (Nat.le_of_dvd (by omega) hfv) hjn
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow_le
  have hdiv : (3 : ℚ) ^ (Nat.log 3 n) / (j : ℚ) =
      ((3 ^ (Nat.log 3 n - v) : ℕ) : ℚ) / (u : ℚ) := by
    have h3v_ne : (3 : ℚ) ^ v ≠ 0 := by positivity
    have hune : (u : ℚ) ≠ 0 := by
      intro h0
      have hu0 : u = 0 := Nat.cast_eq_zero.mp h0
      rw [hu0] at hu; exact hu (dvd_zero 3)
    have hsplit : (3 : ℚ) ^ (Nat.log 3 n) = (3 : ℚ) ^ v * (3 : ℚ) ^ (Nat.log 3 n - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hv_le]
    rw [hj_eq, hsplit]; push_cast; field_simp [h3v_ne, hune]
  rw [hdiv]
  exact pInt_mul hp3 (pInt_mul hp3 (pInt_mul hp3 ha3 hc3)
    (by simpa using pInt_natCast hp3 (3 ^ ((3 * n) / 4 - (3 * (n - j)) / 4 - (3 * (j - 1)) / 4))))
    (pInt_div_nat hp3 (pInt_natCast hp3 _) hu)

/-- **Master All-`n` Clearing Theorem:**
For EVERY `n : ℕ`, `w3DenBound n` clears BOTH `A_seq n` and `B_seq n` simultaneously into `ℤ`! -/
theorem w3DenBound_clears_A_and_B (n : ℕ) :
    (∃ zA : ℤ, (w3DenBound n : ℚ) * A_seq n = (zA : ℚ)) ∧
    (∃ zB : ℤ, (w3DenBound n : ℚ) * B_seq n = (zB : ℚ)) := by
  constructor
  · rcases A_seq_cleared_by_pow_three n with ⟨z, hz⟩
    refine ⟨((∏ p ∈ w3PrimeSet n, p ^ (Nat.log p n) : ℕ) : ℤ) * z, ?_⟩
    simp only [w3DenBound]
    push_cast
    calc
      (3 : ℚ) ^ ((3 * n) / 4) * (∏ p ∈ w3PrimeSet n, (p : ℚ) ^ (Nat.log p n)) * A_seq n
        = (∏ p ∈ w3PrimeSet n, (p : ℚ) ^ (Nat.log p n)) * ((3 : ℚ) ^ ((3 * n) / 4) * A_seq n) := by ring
      _ = (∏ p ∈ w3PrimeSet n, (p : ℚ) ^ (Nat.log p n)) * (z : ℚ) := by rw [hz]
  · set q : ℚ := (w3DenBound n : ℚ) * B_seq n
    have hden1 : q.den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpint : pInt p q := by
        by_cases hp3 : p = 3
        · subst hp3
          by_cases h3in : 3 ∈ w3PrimeSet n
          · have hsplit : (w3DenBound n : ℚ) =
                (3 : ℚ) ^ ((3 * n) / 4 + Nat.log 3 n) *
                  ((∏ r ∈ (w3PrimeSet n).erase 3, r ^ (Nat.log r n) : ℕ) : ℚ) := by
              simp only [w3DenBound]
              rw [← Finset.mul_prod_erase _ _ h3in, pow_add]
              push_cast; ring
            have hqeq : q = ((∏ r ∈ (w3PrimeSet n).erase 3, r ^ (Nat.log r n) : ℕ) : ℚ) *
                ((3 : ℚ) ^ ((3 * n) / 4 + Nat.log 3 n) * B_seq n) := by
              simp only [q, hsplit]; ring
            rw [hqeq]
            exact pInt_mul hp (pInt_natCast hp _) (B_seq_three_adic_bound n)
          · -- 3 ∉ w3PrimeSet n implies n < 3, so Nat.log 3 n = 0!
            have hnlt3 : n < 3 := by
              by_contra hge; push Not at hge
              exact h3in (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, Or.inl (by decide)⟩)
            have hlog0 : Nat.log 3 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hnlt3)
            have hqeq : q = ((∏ r ∈ w3PrimeSet n, r ^ (Nat.log r n) : ℕ) : ℚ) *
                ((3 : ℚ) ^ ((3 * n) / 4 + Nat.log 3 n) * B_seq n) := by
              simp only [q, w3DenBound, hlog0, add_zero]; push_cast; ring
            rw [hqeq]
            exact pInt_mul hp (pInt_natCast hp _) (B_seq_three_adic_bound n)
        · by_cases hpin : p ∈ w3PrimeSet n
          · have hsplit : (w3DenBound n : ℚ) =
                ((3 ^ ((3 * n) / 4) * ∏ r ∈ (w3PrimeSet n).erase p, r ^ (Nat.log r n) : ℕ) : ℚ) *
                  (p : ℚ) ^ (Nat.log p n) := by
              simp only [w3DenBound]
              rw [← Finset.mul_prod_erase _ _ hpin]
              push_cast; ring
            have hqeq : q =
                ((3 ^ ((3 * n) / 4) * ∏ r ∈ (w3PrimeSet n).erase p, r ^ (Nat.log r n) : ℕ) : ℚ) *
                  ((p : ℚ) ^ (Nat.log p n) * B_seq n) := by
              simp only [q, hsplit]; ring
            rw [hqeq]
            exact pInt_mul hp (pInt_natCast hp _) (B_seq_pow_log_pInt hp hp3)
          · -- p ∉ w3PrimeSet n and p ≠ 3: either p > n (so log_p n = 0) or √n < p ≤ n & screened out!
            by_cases hpn : p ≤ n
            · -- Then p > 3 and n < p * p and ¬ (p % 6 = 1 ∧ n % p ≤ (p - 1) / 3)
              have hp3_gt : 3 < p := by
                by_contra hle; push Not at hle
                exact hpin (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, Or.inl hle⟩)
              have hsq : n < p * p := by
                by_contra hle; push Not at hle
                exact hpin (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, Or.inr (Or.inl hle)⟩)
              have hnot_scr : ¬ (p % 6 = 1 ∧ n % p ≤ (p - 1) / 3) := by
                intro hscr
                exact hpin (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, Or.inr (Or.inr hscr)⟩)
              have hBp : pInt p (B_seq n) := fun hdB =>
                hnot_scr (B_seq_large_prime_screen hp hp3_gt hpn hsq hdB)
              exact pInt_mul hp (pInt_natCast hp _) hBp
            · -- p > n implies Nat.log p n = 0, so B_seq_pow_log_pInt gives pInt p (B_seq n)!
              have hlog0 : Nat.log p n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
              have hBp : pInt p (B_seq n) := by
                simpa [hlog0] using B_seq_pow_log_pInt (n := n) hp hp3
              exact pInt_mul hp (pInt_natCast hp _) hBp
      exact hpint hpd
    refine ⟨q.num, ?_⟩
    have h := Rat.mul_den_eq_num q
    rw [hden1, Nat.cast_one, mul_one] at h
    exact h

end W3PadicFrobenius

#print axioms W3PadicFrobenius.u_series_recurrence
#print axioms W3PadicFrobenius.a_gf_eq_A_seq
#print axioms W3PadicFrobenius.b_conv_eq_B_seq
#print axioms W3PadicFrobenius.legendre_factorial_le
#print axioms W3PadicFrobenius.qChoose_pInt_and_mod
#print axioms W3PadicFrobenius.a_gf_pInt_gt_three
#print axioms W3PadicFrobenius.c_gf_pInt_gt_three
#print axioms W3PadicFrobenius.u_series_eq_two_adic_sum
#print axioms W3PadicFrobenius.a_gf_two_int
#print axioms W3PadicFrobenius.c_gf_two_int
#print axioms W3PadicFrobenius.A_seq_cleared_by_pow_three
#print axioms W3PadicFrobenius.A_seq_den_dvd_pow_three
#print axioms W3PadicFrobenius.c_gf_cleared_by_pow_three
#print axioms W3PadicFrobenius.u_series_qModP_eq_zero_of_mod_gt
#print axioms W3PadicFrobenius.c_gf_qModP_eq_zero_of_mod6_eq5
#print axioms W3PadicFrobenius.a_gf_qModP_eq_zero_of_mod6_eq1
#print axioms W3PadicFrobenius.B_seq_large_prime_screen
#print axioms W3PadicFrobenius.w3DenBound_pos
#print axioms W3PadicFrobenius.w3DenBound_clears_A_and_B
