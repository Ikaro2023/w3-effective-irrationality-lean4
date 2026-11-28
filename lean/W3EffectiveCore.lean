import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Equianharmonic CM Period Quotient `W₃ = 2^{-4/3} B(1/3, 1/3)` — Core Recurrence, Casorati Determinant, Telescoper, and Integral Identity

This module formalizes the exact all-`n` algebraic and analytic core for the unsigned
Jacobi–Rodrigues approximation sequence to the equianharmonic CM period quotient
`W₃ = 2^{-4/3} B(1/3, 1/3)`:

1. Exact rational recurrence sequences `A_seq, B_seq : ℕ → ℚ`:
   `3(n+2) u_{n+2} = 3(6n+7) u_{n+1} - (3n+1) u_n` with `(A₀, B₀) = (1, 0)`, `(A₁, B₁) = (1, -2)`.
2. Exact closed-form Casorati determinant for all `n : ℕ`:
   `A_n B_{n+1} - A_{n+1} B_n = (-2 ∏_{k < n} (3k+1)) / (3^n (n+1)!) < 0` (hence `≠ 0`).
3. Exact cleared polynomial identities in `ℚ[X]` for both the base identity `J₀ - J₁ = 2`
   and the all-`n` telescoper `3(n+2) F_{n+2} - 3(6n+7) F_{n+1} + (3n+1) F_n = (R_n F_n)'`.
4. Exact real kernel bounds on `[0, 1]`:
   `0 ≤ x(1-x)/(1+x) ≤ 3 - 2√2`, attained at `x = √2 - 1`.
5. Genuine Lebesgue interval-integral proof on `[0, 1]` for all `n : ℕ`:
   - `w3Integral 0 = 2^{-4/3} ∫₀¹ t^{-2/3} (1-t)^{-2/3} dt` (exact Beta integral `2^{-4/3} B(1/3, 1/3)`),
   - `w3Integral n = A_n * w3Integral 0 + B_n`,
   - `0 < w3Integral n ≤ w3Integral 0 * Real.exp (-Real.log (3 + 2√2) * n)`.
-/

open Polynomial Finset BigOperators Real Set MeasureTheory intervalIntegral

namespace W3EffectiveCore

/-! ## 1. Exact Rational Recurrence and Uniqueness -/

/-- The degree-1-coefficient three-term recurrence
`3(n+2) u_{n+2} = 3(6n+7) u_{n+1} - (3n+1) u_n` with initial values `u0, u1`. -/
def w3Rec (u0 u1 : ℚ) : ℕ → ℚ
  | 0 => u0
  | 1 => u1
  | n + 2 =>
      (3 * (6 * (n : ℚ) + 7) * w3Rec u0 u1 (n + 1) - (3 * (n : ℚ) + 1) * w3Rec u0 u1 n) /
        (3 * ((n : ℚ) + 2))

/-- Rational coefficient sequence `A_n` of `W₃` in `J_n = A_n W₃ + B_n`. -/
def A_seq : ℕ → ℚ := w3Rec 1 1

/-- Rational constant-term sequence `B_n` in `J_n = A_n W₃ + B_n`. -/
def B_seq : ℕ → ℚ := w3Rec 0 (-2)

theorem A_seq_zero : A_seq 0 = 1 := rfl
theorem A_seq_one : A_seq 1 = 1 := rfl
theorem B_seq_zero : B_seq 0 = 0 := rfl
theorem B_seq_one : B_seq 1 = -2 := rfl

theorem w3Rec_recurrence (u0 u1 : ℚ) (n : ℕ) :
    3 * ((n : ℚ) + 2) * w3Rec u0 u1 (n + 2) =
      3 * (6 * (n : ℚ) + 7) * w3Rec u0 u1 (n + 1) - (3 * (n : ℚ) + 1) * w3Rec u0 u1 n := by
  have hden : (3 * ((n : ℚ) + 2)) ≠ 0 := by positivity
  simp only [w3Rec]
  field_simp [hden]

theorem A_seq_recurrence (n : ℕ) :
    3 * ((n : ℚ) + 2) * A_seq (n + 2) =
      3 * (6 * (n : ℚ) + 7) * A_seq (n + 1) - (3 * (n : ℚ) + 1) * A_seq n :=
  w3Rec_recurrence 1 1 n

theorem B_seq_recurrence (n : ℕ) :
    3 * ((n : ℚ) + 2) * B_seq (n + 2) =
      3 * (6 * (n : ℚ) + 7) * B_seq (n + 1) - (3 * (n : ℚ) + 1) * B_seq n :=
  w3Rec_recurrence 0 (-2) n

/-- Uniqueness of solutions to the `W₃` three-term recurrence over any `ℚ`-algebra/field (here `ℚ`). -/
theorem w3Rec_unique (u : ℕ → ℚ) (u0 u1 : ℚ) (h0 : u 0 = u0) (h1 : u 1 = u1)
    (hrec : ∀ n : ℕ, 3 * ((n : ℚ) + 2) * u (n + 2) =
      3 * (6 * (n : ℚ) + 7) * u (n + 1) - (3 * (n : ℚ) + 1) * u n) :
    ∀ n : ℕ, u n = w3Rec u0 u1 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | m + 2 =>
      have hm : u m = w3Rec u0 u1 m := ih m (by omega)
      have hm1 : u (m + 1) = w3Rec u0 u1 (m + 1) := ih (m + 1) (by omega)
      have hden : (3 * ((m : ℚ) + 2)) ≠ 0 := by positivity
      have h1' := hrec m
      have h2' := w3Rec_recurrence u0 u1 m
      rw [hm, hm1] at h1'
      have hmul : 3 * ((m : ℚ) + 2) * u (m + 2) = 3 * ((m : ℚ) + 2) * w3Rec u0 u1 (m + 2) := by
        linarith
      exact mul_left_cancel₀ hden hmul

/-- Real-valued uniqueness: any real sequence satisfying the same recurrence is a linear
combination of `A_seq` and `B_seq` determined by its values at `0` and `1`. -/
theorem w3Rec_real_linear_combination (J : ℕ → ℝ)
    (h1 : J 1 = J 0 - 2)
    (hrec : ∀ n : ℕ, 3 * ((n : ℝ) + 2) * J (n + 2) =
      3 * (6 * (n : ℝ) + 7) * J (n + 1) - (3 * (n : ℝ) + 1) * J n) :
    ∀ n : ℕ, J n = (A_seq n : ℝ) * J 0 + (B_seq n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [A_seq_zero, B_seq_zero]
    | 1 => simp [A_seq_one, B_seq_one, h1]; ring
    | m + 2 =>
      have hm := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hden : (3 * ((m : ℝ) + 2)) ≠ 0 := by positivity
      have hA : (3 * ((m : ℝ) + 2)) * (A_seq (m + 2) : ℝ) =
          3 * (6 * (m : ℝ) + 7) * (A_seq (m + 1) : ℝ) - (3 * (m : ℝ) + 1) * (A_seq m : ℝ) := by
        exact_mod_cast A_seq_recurrence m
      have hB : (3 * ((m : ℝ) + 2)) * (B_seq (m + 2) : ℝ) =
          3 * (6 * (m : ℝ) + 7) * (B_seq (m + 1) : ℝ) - (3 * (m : ℝ) + 1) * (B_seq m : ℝ) := by
        exact_mod_cast B_seq_recurrence m
      have hJ := hrec m
      rw [hm, hm1] at hJ
      have hmul : 3 * ((m : ℝ) + 2) * J (m + 2) =
          3 * ((m : ℝ) + 2) * ((A_seq (m + 2) : ℝ) * J 0 + (B_seq (m + 2) : ℝ)) := by
        linear_combination hJ - J 0 * hA - hB
      exact mul_left_cancel₀ hden hmul

/-! ## 2. Exact All-`n` Closed-Form Casorati Determinant -/

/-- Adjacent Casorati determinant `A_n B_{n+1} - A_{n+1} B_n`. -/
def casorati (n : ℕ) : ℚ :=
  A_seq n * B_seq (n + 1) - A_seq (n + 1) * B_seq n

theorem casorati_zero : casorati 0 = -2 := by
  simp [casorati, A_seq_zero, A_seq_one, B_seq_zero, B_seq_one]

theorem casorati_step (n : ℕ) :
    casorati (n + 1) = ((3 * (n : ℚ) + 1) / (3 * ((n : ℚ) + 2))) * casorati n := by
  have hden : (3 * ((n : ℚ) + 2)) ≠ 0 := by positivity
  have hA := A_seq_recurrence n
  have hB := B_seq_recurrence n
  have hA2 : A_seq (n + 2) =
      (3 * (6 * (n : ℚ) + 7) * A_seq (n + 1) - (3 * (n : ℚ) + 1) * A_seq n) /
        (3 * ((n : ℚ) + 2)) := by
    rw [eq_div_iff hden, mul_comm]; exact hA
  have hB2 : B_seq (n + 2) =
      (3 * (6 * (n : ℚ) + 7) * B_seq (n + 1) - (3 * (n : ℚ) + 1) * B_seq n) /
        (3 * ((n : ℚ) + 2)) := by
    rw [eq_div_iff hden, mul_comm]; exact hB
  simp only [casorati, hA2, hB2]
  field_simp [hden]
  ring

theorem casorati_closed_form (n : ℕ) :
    casorati n =
      (-2 * ∏ k ∈ Finset.range n, (3 * (k : ℚ) + 1)) /
        (3 ^ n * ((n + 1).factorial : ℚ)) := by
  induction n with
  | zero =>
    simp [casorati_zero]
  | succ m ih =>
    have hfac2 : ((m + 1 + 1).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ (m + 1)]
      push_cast; ring
    rw [casorati_step m, ih, Finset.prod_range_succ, pow_succ, hfac2]
    have h3 : (3 : ℚ) ^ m ≠ 0 := by positivity
    have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    field_simp [h3, hf, hm2]

theorem casorati_neg (n : ℕ) : casorati n < 0 := by
  rw [casorati_closed_form]
  have hprod : 0 < ∏ k ∈ Finset.range n, (3 * (k : ℚ) + 1) :=
    Finset.prod_pos (fun k _ => by positivity)
  have hden : 0 < (3 : ℚ) ^ n * ((n + 1).factorial : ℚ) := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hden

theorem casorati_ne_zero (n : ℕ) : casorati n ≠ 0 :=
  ne_of_lt (casorati_neg n)

/-! ## 3. Exact Cleared Polynomial Identities in `ℚ[X]` -/

/-- Cleared polynomial identity for the base antiderivative `w(1 - 2f/3) = (w x(x+3))'`.
Multiplying both sides by `3(1 + X)` yields an exact polynomial identity in `ℚ[X]`. -/
theorem base_antideriv_poly_identity :
    let P0 : ℚ[X] := X * (X + C 3)
    (C 3 * (1 + X) - C 2 * X * (1 - X) : ℚ[X]) =
      C 3 * (1 + X) * Polynomial.derivative P0 - C 2 * (1 + X) * (X + C 3) - C 2 * X * (X + C 3) := by
  dsimp only
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp only [map_ofNat]
  ring

/-- The quadratic numerator factor `Q_n(X) = (3n+2)X² + (6n+3)X - (3n+3)` in the telescoper `R_n`. -/
noncomputable def telePolyQ (n : ℕ) : ℚ[X] :=
  C (3 * (n : ℚ) + 2) * X ^ 2 + C (6 * (n : ℚ) + 3) * X - C (3 * (n : ℚ) + 3)

/-- The numerator polynomial `S_n(X) = X(X-1) Q_n(X)` of `R_n(X) = S_n(X) / ((n+1)(1+X))`. -/
noncomputable def telePolyS (n : ℕ) : ℚ[X] :=
  X * (X - 1) * telePolyQ n

/-- Exact cleared polynomial telescoper identity in `ℚ[X]` for all `n : ℕ`.
Clearing the common denominator `3(n+1)(1+X)²` from
`3(n+2) F_{n+2}/F_n - 3(6n+7) F_{n+1}/F_n + (3n+1) = R_n' + R_n · (F_n'/F_n)`
produces an exact degree-4 polynomial identity in `ℚ[X]`. -/
theorem telescoper_poly_identity (n : ℕ) :
    let nq : ℚ := (n : ℚ)
    let Q := telePolyQ n
    let S := telePolyS n
    (C ((3 * nq + 2) * (3 * nq + 5)) * (X * (1 - X)) ^ 2
      - C (3 * (6 * nq + 7) * (3 * nq + 2)) * (X * (1 - X)) * (1 + X)
      + C (3 * (nq + 1) * (3 * nq + 1)) * (1 + X) ^ 2 : ℚ[X]) =
    C 3 * (Polynomial.derivative S * (1 + X) - S)
      + C (3 * nq - 2) * (X - 1) * Q * (1 + X)
      + C (3 * nq) * X * Q * (1 + X)
      - C (3 * nq + 2) * X * (X - 1) * Q := by
  dsimp only [telePolyS, telePolyQ]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_one]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_one]
  ring

/-! ## 4. Exact Kernel Bounds on `[0, 1]` -/

theorem w3_kernel_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x * (1 - x) / (1 + x) := by
  apply div_nonneg
  · exact mul_nonneg hx0 (sub_nonneg.mpr hx1)
  · linarith

theorem w3_kernel_le_max {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    x * (1 - x) / (1 + x) ≤ 3 - 2 * Real.sqrt 2 := by
  have h1x : 0 < 1 + x := by linarith
  rw [div_le_iff₀ h1x]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ (x - (Real.sqrt 2 - 1)) ^ 2 := sq_nonneg _
  nlinarith

theorem w3_kernel_max_attained :
    (Real.sqrt 2 - 1) * (1 - (Real.sqrt 2 - 1)) / (1 + (Real.sqrt 2 - 1)) =
      3 - 2 * Real.sqrt 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 1 + (Real.sqrt 2 - 1) ≠ 0 := by linarith
  rw [div_eq_iff hden]
  nlinarith

theorem three_sub_two_sqrt_two_eq_exp_neg_log :
    3 - 2 * Real.sqrt 2 = Real.exp (-Real.log (3 + 2 * Real.sqrt 2)) := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 3 + 2 * Real.sqrt 2 := by positivity
  rw [Real.exp_neg, Real.exp_log hpos]
  exact eq_inv_of_mul_eq_one_left (by nlinarith)

/-! ## 5. Real Calculus (`HasDerivAt`) and Genuine Interval Integral Identity -/

/-- Rising factorial `(2/3)_n = ∏_{k < n} (k + 2/3)` in `ℝ`. -/
noncomputable def poch23 (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ((k : ℝ) + 2 / 3)

theorem poch23_zero : poch23 0 = 1 := by simp [poch23]

theorem poch23_succ (n : ℕ) : poch23 (n + 1) = poch23 n * ((n : ℝ) + 2 / 3) := by
  simp [poch23, Finset.prod_range_succ]

theorem poch23_pos (n : ℕ) : 0 < poch23 n :=
  Finset.prod_pos (fun k _ => by positivity)

theorem poch23_div_factorial_le_one (n : ℕ) : poch23 n / (n.factorial : ℝ) ≤ 1 := by
  induction n with
  | zero => simp [poch23_zero]
  | succ m ih =>
    rw [poch23_succ, Nat.factorial_succ]
    push_cast
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hp : 0 ≤ poch23 m / (m.factorial : ℝ) := div_nonneg (poch23_pos m).le hfac.le
    have hstep : ((m : ℝ) + 2 / 3) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm1]; linarith
    have hmul : poch23 m * ((m : ℝ) + 2 / 3) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
        (poch23 m / (m.factorial : ℝ)) * (((m : ℝ) + 2 / 3) / ((m : ℝ) + 1)) := by
      field_simp [hfac.ne', hm1.ne']
    rw [hmul]
    nlinarith

/-- The unsigned Jacobi–Rodrigues integrand
`F_n(x) = 2^{-1/3} ((2/3)_n / n!) x^{-2/3} (1+x)^{-2/3} (x(1-x)/(1+x))^n`. -/
noncomputable def w3Integrand (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / 3) * (poch23 n / (n.factorial : ℝ)) *
    (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3)) * (x * (1 - x) / (1 + x)) ^ n

/-- The unsigned integral sequence `J_n = ∫₀¹ F_n(x) dx`. -/
noncomputable def w3Integral (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, w3Integrand n x

/-- Base antiderivative `2^{-1/3} x^{1/3} (1+x)^{-2/3} (x + 3)` for `J₀ - J₁ = 2`. -/
noncomputable def w3BaseAntideriv (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / 3) * (x ^ ((1 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) * (x + 3))

/-- Telescoping antiderivative `R_n(x) F_n(x)` written in continuous form on `[0, 1]`. -/
noncomputable def w3Antideriv (n : ℕ) (x : ℝ) : ℝ :=
  -((2 : ℝ) ^ (-(1 : ℝ) / 3) * (poch23 n / ((n + 1).factorial : ℝ))) *
    ((3 * (n : ℝ) + 2) * x ^ 2 + (6 * (n : ℝ) + 3) * x - (3 * (n : ℝ) + 3)) *
    x ^ ((n : ℝ) + 1 / 3) * (1 - x) ^ (n + 1) * (1 + x) ^ (-((n : ℝ) + 5 / 3))

theorem w3BaseAntideriv_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt w3BaseAntideriv (w3Integrand 0 x - w3Integrand 1 x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1x : 0 < 1 + x := by linarith
  have h1x0 : 1 + x ≠ 0 := ne_of_gt h1x
  have hd1 : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 3))
      (((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0)
  have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(2 : ℝ) / 3))
      ((-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3 - 1)) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / 3) (Or.inl h1x0)).comp x
      ((hasDerivAt_id x).const_add (1 : ℝ))
    simpa [Function.comp_def] using hcomp
  have hd3 : HasDerivAt (fun t : ℝ => t + 3) 1 x := by
    simpa using (hasDerivAt_id x).add_const (3 : ℝ)
  have hd12 := hd1.mul hd2
  have hd123 := hd12.mul hd3
  have hdall := hd123.const_mul ((2 : ℝ) ^ (-(1 : ℝ) / 3))
  refine hdall.congr_deriv ?_
  have hxp1 : x ^ ((1 : ℝ) / 3) = x ^ (-(2 : ℝ) / 3) * x := by
    rw [← Real.rpow_add_one hx0]; norm_num
  have h1xp1 : (1 + x) ^ (-(2 : ℝ) / 3 - 1) = (1 + x) ^ (-(2 : ℝ) / 3) / (1 + x) := by
    rw [Real.rpow_sub h1x, Real.rpow_one]
  have hxp2 : x ^ ((1 : ℝ) / 3 - 1) = x ^ (-(2 : ℝ) / 3) := by norm_num
  simp only [Pi.mul_apply, w3Integrand, poch23_zero, poch23_succ, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, Nat.cast_zero, zero_add]
  rw [hxp1, h1xp1, hxp2]
  field_simp [h1x0]
  ring

theorem w3Antideriv_hasDerivAt (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (w3Antideriv n)
      (3 * ((n : ℝ) + 2) * w3Integrand (n + 2) x
        - 3 * (6 * (n : ℝ) + 7) * w3Integrand (n + 1) x
        + (3 * (n : ℝ) + 1) * w3Integrand n x) x := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1x : 0 < 1 + x := by linarith
  have h1xne : 1 + x ≠ 0 := ne_of_gt h1x
  -- Derivatives of the 4 x-dependent factors of w3Antideriv n
  let Q : ℝ → ℝ := fun t => (3 * (n : ℝ) + 2) * t ^ 2 + (6 * (n : ℝ) + 3) * t - (3 * (n : ℝ) + 3)
  let Q' : ℝ := 2 * (3 * (n : ℝ) + 2) * x + (6 * (n : ℝ) + 3)
  have hdQ : HasDerivAt Q Q' x := by
    have h1 : HasDerivAt (fun t : ℝ => (3 * (n : ℝ) + 2) * t ^ 2)
        ((3 * (n : ℝ) + 2) * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (3 * (n : ℝ) + 2)
    have h2 : HasDerivAt (fun t : ℝ => (6 * (n : ℝ) + 3) * t) ((6 * (n : ℝ) + 3) * 1) x :=
      (hasDerivAt_id x).const_mul (6 * (n : ℝ) + 3)
    have h3 : HasDerivAt (fun _ : ℝ => (3 * (n : ℝ) + 3)) 0 x := hasDerivAt_const x _
    refine ((h1.add h2).sub h3).congr_deriv ?_
    dsimp only [Q']; ring
  have hdX : HasDerivAt (fun t : ℝ => t ^ ((n : ℝ) + 1 / 3))
      (((n : ℝ) + 1 / 3) * x ^ (((n : ℝ) + 1 / 3) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hdM : HasDerivAt (fun t : ℝ => (1 - t) ^ (n + 1))
      (-(((n : ℝ) + 1) * (1 - x) ^ n)) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun t : ℝ => (1 - t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (1 - x) ^ n * (-1)) x := by
      simpa [Function.comp_def] using (hasDerivAt_pow (n + 1) (1 - x)).comp x hsub
    refine hpow.congr_deriv ?_
    push_cast; ring
  have hdP : HasDerivAt (fun t : ℝ => (1 + t) ^ (-((n : ℝ) + 5 / 3)))
      (-((n : ℝ) + 5 / 3) * (1 + x) ^ (-((n : ℝ) + 5 / 3) - 1)) x := by
    have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hrp := (Real.hasDerivAt_rpow_const (p := -((n : ℝ) + 5 / 3)) (Or.inl h1xne)).comp x hadd
    simpa [Function.comp_def] using hrp
  set C0 : ℝ := -((2 : ℝ) ^ (-(1 : ℝ) / 3) * (poch23 n / ((n + 1).factorial : ℝ)))
  have hdall : HasDerivAt (w3Antideriv n)
      (((((C0 * Q') * x ^ ((n : ℝ) + 1 / 3) +
          (C0 * Q x) * (((n : ℝ) + 1 / 3) * x ^ (((n : ℝ) + 1 / 3) - 1))) * (1 - x) ^ (n + 1) +
          ((C0 * Q x) * x ^ ((n : ℝ) + 1 / 3)) * (-(((n : ℝ) + 1) * (1 - x) ^ n))) *
          (1 + x) ^ (-((n : ℝ) + 5 / 3)) +
          (((C0 * Q x) * x ^ ((n : ℝ) + 1 / 3)) * (1 - x) ^ (n + 1)) *
          (-((n : ℝ) + 5 / 3) * (1 + x) ^ (-((n : ℝ) + 5 / 3) - 1)))) x := by
    have h1 := hdQ.const_mul C0
    have h2 := h1.mul hdX
    have h3 := h2.mul hdM
    exact h3.mul hdP
  refine hdall.congr_deriv ?_
  -- Express all fractional powers in terms of W = x^{-2/3} (1+x)^{-2/3} (x(1-x)/(1+x))^n
  have hXn : x ^ ((n : ℝ) + 1 / 3) = x ^ (-(2 : ℝ) / 3) * x ^ n * x := by
    rw [← Real.rpow_natCast x n, ← Real.rpow_add hx0, ← Real.rpow_add_one hxne]
    congr 1; ring
  have hXn1 : x ^ (((n : ℝ) + 1 / 3) - 1) = x ^ (-(2 : ℝ) / 3) * x ^ n := by
    rw [← Real.rpow_natCast x n, ← Real.rpow_add hx0]
    congr 1; ring
  have hPn : (1 + x) ^ (-((n : ℝ) + 5 / 3)) = (1 + x) ^ (-(2 : ℝ) / 3) / ((1 + x) ^ n * (1 + x)) := by
    rw [eq_div_iff (by positivity : (1 + x) ^ n * (1 + x) ≠ 0)]
    rw [← Real.rpow_natCast (1 + x) n, ← Real.rpow_add_one h1xne, ← Real.rpow_add h1x]
    congr 1; ring
  have hPn1 : (1 + x) ^ (-((n : ℝ) + 5 / 3) - 1) =
      (1 + x) ^ (-(2 : ℝ) / 3) / ((1 + x) ^ n * (1 + x) ^ 2) := by
    rw [eq_div_iff (by positivity : (1 + x) ^ n * (1 + x) ^ 2 ≠ 0)]
    rw [← Real.rpow_natCast (1 + x) n, ← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add h1x,
      ← Real.rpow_add h1x]
    congr 1; push_cast; ring
  have hMn : (1 - x) ^ (n + 1) = (1 - x) ^ n * (1 - x) := by rw [pow_succ]
  -- Expand w3Integrand (n+2), (n+1), n
  have hpoch1 : poch23 (n + 1) = poch23 n * ((n : ℝ) + 2 / 3) := poch23_succ n
  have hpoch2 : poch23 (n + 2) = poch23 n * ((n : ℝ) + 2 / 3) * ((n : ℝ) + 5 / 3) := by
    rw [poch23_succ, poch23_succ]; push_cast; ring
  have hfac1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfacne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2ne : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hfn1 : (x * (1 - x) / (1 + x)) ^ (n + 1) =
      (x * (1 - x) / (1 + x)) ^ n * (x * (1 - x) / (1 + x)) := pow_succ _ n
  have hfn2 : (x * (1 - x) / (1 + x)) ^ (n + 2) =
      (x * (1 - x) / (1 + x)) ^ n * (x * (1 - x) / (1 + x)) ^ 2 := by
    rw [pow_add]
  have hfn_split : (x * (1 - x) / (1 + x)) ^ n = x ^ n * (1 - x) ^ n / (1 + x) ^ n := by
    rw [div_pow, mul_pow]
  simp only [w3Integrand, C0, Q, Q']
  rw [hXn, hXn1, hPn, hPn1, hMn, hpoch1, hpoch2, hfac1, hfac2, hfn1, hfn2, hfn_split]
  have h1xpow : (1 + x) ^ n ≠ 0 := by positivity
  field_simp [h1xne, h1xpow, hfacne, hn1ne, hn2ne]
  ring

theorem w3Integrand_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (w3Integrand n) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (-(2 : ℝ) / 3)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)
  have hcont : ContinuousOn
      (fun x : ℝ => (2 : ℝ) ^ (-(1 : ℝ) / 3) * (poch23 n / (n.factorial : ℝ)) *
        (1 + x) ^ (-(2 : ℝ) / 3) * (x * (1 - x) / (1 + x)) ^ n) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine (((continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        (fun x hx => Or.inl (by dsimp; linarith [hx.1])))).mul ?_))
    refine ContinuousOn.pow ?_ n
    exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.add continuousOn_id) (fun x hx => by dsimp; linarith [hx.1])
  have hmul := hrpow.mul_continuousOn hcont
  refine hmul.congr_ae ?_
  filter_upwards with x
  simp only [w3Integrand]
  ring

theorem w3Integral_zero_sub_one : w3Integral 0 - w3Integral 1 = 2 := by
  have hint : IntervalIntegrable (fun x => w3Integrand 0 x - w3Integrand 1 x) volume 0 1 :=
    (w3Integrand_intervalIntegrable 0).sub (w3Integrand_intervalIntegrable 1)
  have hcont : ContinuousOn w3BaseAntideriv (Icc (0 : ℝ) 1) := by
    unfold w3BaseAntideriv
    refine continuousOn_const.mul ?_
    refine ((ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr (by norm_num))).mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        (fun x hx => Or.inl (by dsimp; linarith [hx.1])))).mul
      (continuousOn_id.add continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont (fun x hx => w3BaseAntideriv_hasDerivAt hx.1) hint
  rw [intervalIntegral.integral_sub (w3Integrand_intervalIntegrable 0)
    (w3Integrand_intervalIntegrable 1)] at hftc
  have hb0 : w3BaseAntideriv 0 = 0 := by
    simp [w3BaseAntideriv]
  have hb1 : w3BaseAntideriv 1 = 2 := by
    simp only [w3BaseAntideriv, Real.one_rpow, one_mul]
    norm_num only
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num [Real.rpow_neg_one]
  simpa [w3Integral, hb0, hb1] using hftc

theorem w3Integral_recurrence (n : ℕ) :
    3 * ((n : ℝ) + 2) * w3Integral (n + 2) =
      3 * (6 * (n : ℝ) + 7) * w3Integral (n + 1) - (3 * (n : ℝ) + 1) * w3Integral n := by
  have hint : IntervalIntegrable
      (fun x => 3 * ((n : ℝ) + 2) * w3Integrand (n + 2) x
        - 3 * (6 * (n : ℝ) + 7) * w3Integrand (n + 1) x
        + (3 * (n : ℝ) + 1) * w3Integrand n x) volume 0 1 :=
    (((w3Integrand_intervalIntegrable (n + 2)).const_mul _).sub
      ((w3Integrand_intervalIntegrable (n + 1)).const_mul _)).add
      ((w3Integrand_intervalIntegrable n).const_mul _)
  have hcont : ContinuousOn (w3Antideriv n) (Icc (0 : ℝ) 1) := by
    unfold w3Antideriv
    have hQ : ContinuousOn
        (fun x : ℝ => (3 * (n : ℝ) + 2) * x ^ 2 + (6 * (n : ℝ) + 3) * x - (3 * (n : ℝ) + 3))
        (Icc (0 : ℝ) 1) :=
      ((continuousOn_const.mul (continuousOn_id.pow 2)).add
        (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
    refine (((continuousOn_const.mul hQ).mul
      (ContinuousOn.rpow_const continuousOn_id
        (fun _ _ => Or.inr (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 3)))).mul
      ((continuousOn_const.sub continuousOn_id).pow (n + 1))).mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
        (fun x hx => Or.inl (by dsimp; linarith [hx.1])))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont (fun x hx => w3Antideriv_hasDerivAt n hx.1 hx.2) hint
  have ha0 : w3Antideriv n 0 = 0 := by
    unfold w3Antideriv
    rw [Real.zero_rpow (by positivity : ((n : ℝ) + 1 / 3) ≠ 0)]
    ring
  have ha1 : w3Antideriv n 1 = 0 := by
    simp [w3Antideriv]
  rw [ha0, ha1, sub_zero] at hftc
  rw [intervalIntegral.integral_add
      (((w3Integrand_intervalIntegrable (n + 2)).const_mul _).sub
        ((w3Integrand_intervalIntegrable (n + 1)).const_mul _))
      ((w3Integrand_intervalIntegrable n).const_mul _),
    intervalIntegral.integral_sub
      ((w3Integrand_intervalIntegrable (n + 2)).const_mul _)
      ((w3Integrand_intervalIntegrable (n + 1)).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  simp only [w3Integral]
  linarith

/-- Main all-`n` linear-form identity: `J_n = A_n J₀ + B_n` for EVERY `n : ℕ`. -/
theorem w3Integral_eq_linear_form (n : ℕ) :
    w3Integral n = (A_seq n : ℝ) * w3Integral 0 + (B_seq n : ℝ) :=
  w3Rec_real_linear_combination w3Integral (by linarith [w3Integral_zero_sub_one])
    w3Integral_recurrence n

/-- Exact real Beta-integral identification:
`w3Integral 0 = 2^{-4/3} ∫₀¹ t^{-2/3} (1 - t)^{-2/3} dt` (`= 2^{-4/3} B(1/3, 1/3)`). -/
theorem w3Integral_zero_eq_beta :
    w3Integral 0 =
      (2 : ℝ) ^ (-(4 : ℝ) / 3) * ∫ t in (0 : ℝ)..1, t ^ (-(2 : ℝ) / 3) * (1 - t) ^ (-(2 : ℝ) / 3) := by
  let g : ℝ → ℝ := fun u => u ^ (-(2 : ℝ) / 3) * (1 - u) ^ (-(2 : ℝ) / 3)
  let φ : ℝ → ℝ := fun x => x / (1 + x)
  let φ' : ℝ → ℝ := fun x => 1 / (1 + x) ^ 2
  have hφ_cont : ContinuousOn φ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) (fun x hx => by linarith [hx.1])
  have hφ_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt φ (φ' x) x := by
    intro x hx
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hd := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add (1 : ℝ)) h1x
    refine hd.congr_deriv ?_
    dsimp only [φ', id]; field_simp [h1x]; ring
  have hφ'_nn : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ φ' x := by
    intro x _; dsimp only [φ']; positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hφ_cont hφ_deriv hφ'_nn
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  have hφ1 : φ 1 = 1 / 2 := by norm_num [φ]
  rw [hφ0, hφ1] at hsub
  have heq_int : (∫ x in (0 : ℝ)..1, (g ∘ φ) x * φ' x) =
      ∫ x in (0 : ℝ)..1, x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hmeas : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hmeas] with x hx0 hmem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    have hxpos : 0 < x := lt_of_le_of_ne (le_of_lt hmem.1) hx0.symm
    have h1xpos : 0 < 1 + x := by linarith
    have h1xne : 1 + x ≠ 0 := ne_of_gt h1xpos
    simp only [Function.comp_apply, g, φ, φ']
    have h1m : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp [h1xne]; ring
    rw [h1m, Real.div_rpow hxpos.le h1xpos.le, Real.div_rpow (by norm_num) h1xpos.le,
      Real.one_rpow]
    have hpow : (1 + x) ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) * (1 + x) ^ 2 =
        (1 + x) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add h1xpos, ← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add h1xpos]
      congr 1; norm_num
    have hinv : ((1 + x) ^ ((2 : ℝ) / 3))⁻¹ = (1 + x) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_neg h1xpos.le]; congr 1; ring
    have hpos1 : (1 + x) ^ (-(2 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1xpos _)
    have hpos2 : (1 + x) ^ 2 ≠ 0 := by positivity
    calc
      x ^ (-(2 : ℝ) / 3) / (1 + x) ^ (-(2 : ℝ) / 3) * (1 / (1 + x) ^ (-(2 : ℝ) / 3)) *
          (1 / (1 + x) ^ 2)
        = x ^ (-(2 : ℝ) / 3) *
            ((1 + x) ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) * (1 + x) ^ 2)⁻¹ := by
          field_simp [hpos1, hpos2]
      _ = x ^ (-(2 : ℝ) / 3) * ((1 + x) ^ ((2 : ℝ) / 3))⁻¹ := by rw [hpow]
      _ = x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) := by rw [hinv]
  -- Split ∫₀¹ g = ∫₀^{1/2} g + ∫_{1/2}¹ g and use symmetry u ↦ 1 - u
  have hg_left : IntervalIntegrable g volume 0 (1 / 2) := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
      (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)
    refine hr.mul_continuousOn ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      (fun x hx => Or.inl (by dsimp; linarith [hx.2]))
  have hg_right : IntervalIntegrable g volume (1 / 2) 1 := by
    have hsym := hg_left.comp_sub_left (1 : ℝ)
    have h1 : (1 : ℝ) - 0 = 1 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2] at hsym
    refine hsym.symm.congr_ae ?_
    filter_upwards with u
    simp only [g, sub_sub_cancel]; ring
  have hsym_eq : (∫ u in (1 / 2 : ℝ)..1, g u) = ∫ u in (0 : ℝ)..(1 / 2), g u := by
    have hc := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    have h1 : (1 : ℝ) - 1 = 0 := by norm_num
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h2] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [g, sub_sub_cancel]; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_left hg_right
  have hfull : (∫ u in (0 : ℝ)..1, g u) = 2 * ∫ u in (0 : ℝ)..(1 / 2), g u := by
    linarith [hsplit, hsym_eq]
  have hw0 : w3Integral 0 =
      (2 : ℝ) ^ (-(1 : ℝ) / 3) * ∫ x in (0 : ℝ)..1, x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3) := by
    simp only [w3Integral, w3Integrand, poch23_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, pow_zero]
    rw [intervalIntegral.integral_const_mul]
  rw [hw0, ← heq_int, hsub, hfull]
  have hpow2 : (2 : ℝ) ^ (-(4 : ℝ) / 3) * 2 = (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rw [← mul_assoc, hpow2]

/-- Strict positivity of every unsigned integral `J_n > 0`. -/
theorem w3Integral_pos (n : ℕ) : 0 < w3Integral n := by
  have hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w3Integrand n x := by
    intro x hx
    simp only [w3Integrand]
    have h1 : 0 < (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < poch23 n / (n.factorial : ℝ) := div_pos (poch23_pos n) (by positivity)
    have h3 : 0 < x ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hx.1 _
    have h4 : 0 < (1 + x) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    have h5 : 0 < (x * (1 - x) / (1 + x)) ^ n :=
      pow_pos (div_pos (mul_pos hx.1 (by linarith [hx.2])) (by linarith [hx.1])) n
    positivity
  have hhalf_int : IntervalIntegrable (w3Integrand n) volume (1 / 4) (3 / 4) :=
    (w3Integrand_intervalIntegrable n).mono_set (by
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hleft_int : IntervalIntegrable (w3Integrand n) volume 0 (1 / 4) :=
    (w3Integrand_intervalIntegrable n).mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hright_int : IntervalIntegrable (w3Integrand n) volume (3 / 4) 1 :=
    (w3Integrand_intervalIntegrable n).mono_set (by
      rw [uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 4), w3Integrand n x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx => by
      simp only [w3Integrand]
      have h1' : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
      have h2' : 0 ≤ poch23 n / (n.factorial : ℝ) := div_nonneg (poch23_pos n).le (by positivity)
      have h3' : 0 ≤ x ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg hx.1 _
      have h4' : 0 ≤ (1 + x) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (by linarith [hx.1]) _
      have h5' : 0 ≤ (x * (1 - x) / (1 + x)) ^ n :=
        pow_nonneg (w3_kernel_nonneg hx.1 (by linarith [hx.2])) n
      positivity
  have h3 : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, w3Integrand n x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx => by
      simp only [w3Integrand]
      have h1' : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
      have h2' : 0 ≤ poch23 n / (n.factorial : ℝ) := div_nonneg (poch23_pos n).le (by positivity)
      have h3' : 0 ≤ x ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (by linarith [hx.1]) _
      have h4' : 0 ≤ (1 + x) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (by linarith [hx.1]) _
      have h5' : 0 ≤ (x * (1 - x) / (1 + x)) ^ n :=
        pow_nonneg (w3_kernel_nonneg (by linarith [hx.1]) hx.2) n
      positivity
  have hcont_mid : ContinuousOn (w3Integrand n) (Icc (1 / 4 : ℝ) (3 / 4)) := by
    unfold w3Integrand
    refine ((continuousOn_const.mul
      ((ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (by dsimp; linarith [hx.1]))).mul
       (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
         (fun x hx => Or.inl (by dsimp; linarith [hx.1]))))).mul ?_)
    exact ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.add continuousOn_id) (fun x hx => by dsimp; linarith [hx.1])).pow n
  have h2 : 0 < ∫ x in (1 / 4 : ℝ)..(3 / 4), w3Integrand n x :=
    intervalIntegral.integral_pos (by norm_num) hcont_mid
      (fun x hx => (hnn x ⟨by linarith [hx.1], by linarith [hx.2]⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hnn (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hleft_int hhalf_int
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hleft_int.trans hhalf_int) hright_int
  simp only [w3Integral]
  linarith

/-- Exponential decay bound `J_n ≤ J₀ * exp (-log(3 + 2√2) * n)` for ALL `n : ℕ`. -/
theorem w3Integral_le_exp_decay (n : ℕ) :
    w3Integral n ≤ w3Integral 0 * Real.exp (-Real.log (3 + 2 * Real.sqrt 2) * (n : ℝ)) := by
  have hexp : Real.exp (-Real.log (3 + 2 * Real.sqrt 2) * (n : ℝ)) =
      (3 - 2 * Real.sqrt 2) ^ n := by
    rw [three_sub_two_sqrt_two_eq_exp_neg_log, ← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp]
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
      w3Integrand n x ≤ w3Integrand 0 x * (3 - 2 * Real.sqrt 2) ^ n := by
    intro x hx
    simp only [w3Integrand, poch23_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, pow_zero]
    have hw : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) * (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3)) := by
      have h1 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
      have h2 : 0 ≤ x ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg hx.1 _
      have h3 : 0 ≤ (1 + x) ^ (-(2 : ℝ) / 3) := Real.rpow_nonneg (by linarith [hx.1]) _
      positivity
    have hf0 : 0 ≤ x * (1 - x) / (1 + x) := w3_kernel_nonneg hx.1 hx.2
    have hf1 : x * (1 - x) / (1 + x) ≤ 3 - 2 * Real.sqrt 2 := w3_kernel_le_max hx.1 hx.2
    have hpow : (x * (1 - x) / (1 + x)) ^ n ≤ (3 - 2 * Real.sqrt 2) ^ n :=
      pow_le_pow_left₀ hf0 hf1 n
    have hp : poch23 n / (n.factorial : ℝ) ≤ 1 := poch23_div_factorial_le_one n
    have hp0 : 0 ≤ poch23 n / (n.factorial : ℝ) := div_nonneg (poch23_pos n).le (by positivity)
    calc
      (2 : ℝ) ^ (-(1 : ℝ) / 3) * (poch23 n / (n.factorial : ℝ)) *
          (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3)) * (x * (1 - x) / (1 + x)) ^ n
        = (poch23 n / (n.factorial : ℝ)) *
            ((2 : ℝ) ^ (-(1 : ℝ) / 3) * (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3))) *
            (x * (1 - x) / (1 + x)) ^ n := by ring
      _ ≤ 1 * ((2 : ℝ) ^ (-(1 : ℝ) / 3) * (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3))) *
            (3 - 2 * Real.sqrt 2) ^ n := by
          gcongr
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 3) * (x ^ (-(2 : ℝ) / 3) * (1 + x) ^ (-(2 : ℝ) / 3)) *
            (3 - 2 * Real.sqrt 2) ^ n := by ring
  have hint_rhs : IntervalIntegrable
      (fun x => w3Integrand 0 x * (3 - 2 * Real.sqrt 2) ^ n) volume 0 1 :=
    (w3Integrand_intervalIntegrable 0).mul_const _
  calc
    w3Integral n
      ≤ ∫ x in (0 : ℝ)..1, w3Integrand 0 x * (3 - 2 * Real.sqrt 2) ^ n :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (w3Integrand_intervalIntegrable n) hint_rhs hpt
    _ = w3Integral 0 * (3 - 2 * Real.sqrt 2) ^ n :=
        intervalIntegral.integral_mul_const _ _

end W3EffectiveCore

#print axioms W3EffectiveCore.w3Rec_recurrence
#print axioms W3EffectiveCore.A_seq_recurrence
#print axioms W3EffectiveCore.B_seq_recurrence
#print axioms W3EffectiveCore.w3Rec_unique
#print axioms W3EffectiveCore.casorati_closed_form
#print axioms W3EffectiveCore.casorati_neg
#print axioms W3EffectiveCore.casorati_ne_zero
#print axioms W3EffectiveCore.base_antideriv_poly_identity
#print axioms W3EffectiveCore.telescoper_poly_identity
#print axioms W3EffectiveCore.w3_kernel_nonneg
#print axioms W3EffectiveCore.w3_kernel_le_max
#print axioms W3EffectiveCore.w3_kernel_max_attained
#print axioms W3EffectiveCore.w3BaseAntideriv_hasDerivAt
#print axioms W3EffectiveCore.w3Antideriv_hasDerivAt
#print axioms W3EffectiveCore.w3Integral_zero_sub_one
#print axioms W3EffectiveCore.w3Integral_recurrence
#print axioms W3EffectiveCore.w3Integral_eq_linear_form
#print axioms W3EffectiveCore.w3Integral_zero_eq_beta
#print axioms W3EffectiveCore.w3Integral_pos
#print axioms W3EffectiveCore.w3Integral_le_exp_decay
