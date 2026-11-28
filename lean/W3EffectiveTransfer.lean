import W3EffectiveCore
import W3PadicFrobenius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Effective Irrationality Transfer Theorem, Certified Real Enclosures, and Instantiations (`W₃` & Apéry `ζ(3)`)

This module formalizes:
1. The completely general **all-`q ≥ 1` effective irrationality transfer theorem**
   (`effective_irrationality_transfer`) and its threshold version (`effective_irrationality_transfer_from_N0`).
2. Elementary calculus bounds on `Real.log ((1 + t) / (1 - t))` via `artanh` Taylor polynomials
   (proved directly from `HasDerivAt` and `monotoneOn_of_deriv_nonneg`), giving certified 13-digit
   enclosures for `Real.log 2` and `λ = Real.log (3 + 2√2)`.
3. Unconditional real-number proof of the `W₃` effective irrationality measure exponent bound:
   `0 < λ - δ` and `1 + (λ + δ) / (λ - δ) < 4.9225204` (`49225204 / 10^7`),
   where `λ = Real.log (3 + 2√2)` and `δ = 3/2 - π / (4√3)`.
4. End-to-end instantiation for `W₃ = w3Integral 0 = 2^{-4/3} B(1/3, 1/3)` combining:
   - `W3EffectiveCore.w3Integral_eq_linear_form`, `w3Integral_le_exp_decay`, `casorati_ne_zero`,
   - `W3PadicFrobenius.w3DenBound_pos`, `w3DenBound_clears_A_and_B`,
   - and the analytic denominator/height growth hypotheses (Tier B: Bennett–Martin–O'Bryant–Rechnitzer
     AP prime bounds + Cauchy estimate), yielding `|W₃ - p / q| ≥ c · q^{-4.9225204}` for all `q ≥ Q₀`.
5. Unconditional real-number verification of the explicit **all-`q ≥ 1` Apéry `ζ(3)` constants**:
   - `1 + h < 17.2393978922 < 17.239398`,
   - `[4 H² (4 ζ(3))^h]⁻¹ > 3.578983 × 10⁻¹⁸`,
   - and the resulting all-`q ≥ 1` inequality `|ζ(3) - p / q| ≥ 3.578983e-18 · q^{-17.239398}`
     (and sharper `q^{-17.2393978922}`), together with a certified 14-term telescoping upper bound
     `∑' n : ℕ, ((n + 1 : ℝ) ^ 3)⁻¹ < 1.2020569033`.
-/

open Finset BigOperators Real Set W3EffectiveCore W3PadicFrobenius

namespace W3EffectiveTransfer

/-! ## 1. General All-`q` and Threshold Effective Irrationality Transfer Theorems -/

/-- Adjacent Casorati nonvanishing forces at least one of `n, n+1` to yield a nonzero
integer linear combination `a_j p + b_j q ≠ 0` for any `p : ℤ`, `q : ℕ` (`q ≠ 0`). -/
theorem exists_nonzero_form_of_casorati {A B : ℕ → ℚ} {D : ℕ → ℕ}
    (hDpos : ∀ n, 0 < D n)
    (hInt : ∀ n, (∃ zA : ℤ, (D n : ℚ) * A n = (zA : ℚ)) ∧
                 (∃ zB : ℤ, (D n : ℚ) * B n = (zB : ℚ)))
    (hCas : ∀ n, A n * B (n + 1) - A (n + 1) * B n ≠ 0)
    (n : ℕ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ j ∈ ({n, n + 1} : Finset ℕ),
      (1 : ℝ) ≤ |((D j : ℝ) * (A j : ℝ)) * (p : ℝ) + ((D j : ℝ) * (B j : ℝ)) * (q : ℝ)| := by
  rcases hInt n with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
  rcases hInt (n + 1) with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  have hdet_ne : a0 * b1 - a1 * b0 ≠ 0 := by
    intro h0
    have hq0 : ((a0 * b1 - a1 * b0 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    have hqeq : ((a0 * b1 - a1 * b0 : ℤ) : ℚ) =
        ((D n : ℚ) * (D (n + 1) : ℚ)) * (A n * B (n + 1) - A (n + 1) * B n) := by
      push_cast
      rw [← ha0, ← hb0, ← ha1, ← hb1]
      ring
    rw [hqeq] at hq0
    have hDn : (D n : ℚ) * (D (n + 1) : ℚ) ≠ 0 := by
      have := hDpos n; have := hDpos (n + 1); positivity
    exact hCas n ((mul_eq_zero.mp hq0).resolve_left hDn)
  have hnotboth : ¬ (a0 * p + b0 * (q : ℤ) = 0 ∧ a1 * p + b1 * (q : ℤ) = 0) := by
    rintro ⟨h0, h1⟩
    have hqmul : (a0 * b1 - a1 * b0) * (q : ℤ) = 0 := by
      linear_combination a0 * h1 - a1 * h0
    have hqne : (q : ℤ) ≠ 0 := by omega
    exact hdet_ne ((mul_eq_zero.mp hqmul).resolve_right hqne)
  have ha0R : (D n : ℝ) * (A n : ℝ) = (a0 : ℝ) := by exact_mod_cast ha0
  have hb0R : (D n : ℝ) * (B n : ℝ) = (b0 : ℝ) := by exact_mod_cast hb0
  have ha1R : (D (n + 1) : ℝ) * (A (n + 1) : ℝ) = (a1 : ℝ) := by exact_mod_cast ha1
  have hb1R : (D (n + 1) : ℝ) * (B (n + 1) : ℝ) = (b1 : ℝ) := by exact_mod_cast hb1
  by_cases h0 : a0 * p + b0 * (q : ℤ) = 0
  · have h1 : a1 * p + b1 * (q : ℤ) ≠ 0 := fun h1 => hnotboth ⟨h0, h1⟩
    refine ⟨n + 1, by simp, ?_⟩
    rw [ha1R, hb1R]
    have hcast : (a1 : ℝ) * (p : ℝ) + (b1 : ℝ) * (q : ℝ) = ((a1 * p + b1 * (q : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, ← Int.cast_abs]
    have hge : (1 : ℤ) ≤ |a1 * p + b1 * (q : ℤ)| := Int.one_le_abs h1
    exact_mod_cast hge
  · refine ⟨n, by simp, ?_⟩
    rw [ha0R, hb0R]
    have hcast : (a0 : ℝ) * (p : ℝ) + (b0 : ℝ) * (q : ℝ) = ((a0 * p + b0 * (q : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast, ← Int.cast_abs]
    have hge : (1 : ℤ) ≤ |a0 * p + b0 * (q : ℤ)| := Int.one_le_abs h0
    exact_mod_cast hge

/-- **General Threshold Effective Irrationality Transfer Theorem:**
Given rational sequences `A, B`, positive clearing multipliers `D`, adjacent Casorati nonvanishing,
and exponential error/height bounds valid for all `n ≥ N₀`:
- `|D_n (A_n W + B_n)| ≤ C₁ exp(-α n)` (`C₁ > 0, α > 0`),
- `|D_n A_n| ≤ C₂ exp(γ n)` (`C₂ > 0, γ > 0`),
for every `p : ℤ` and every `q : ℕ` (`q ≥ 1`) satisfying `exp(α N₀) ≤ 2 C₁ q`:
`|W - p / q| ≥ (2 C₂ exp(2γ) (2 C₁)^{γ/α})⁻¹ · q^{-(1 + γ/α)}`. -/
theorem effective_irrationality_transfer_from_N0
    {W : ℝ} {A B : ℕ → ℚ} {D : ℕ → ℕ} {C1 C2 α γ : ℝ} {N0 : ℕ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hα : 0 < α) (hγ : 0 < γ)
    (hDpos : ∀ n, 0 < D n)
    (hInt : ∀ n, (∃ zA : ℤ, (D n : ℚ) * A n = (zA : ℚ)) ∧
                 (∃ zB : ℤ, (D n : ℚ) * B n = (zB : ℚ)))
    (hCas : ∀ n, A n * B (n + 1) - A (n + 1) * B n ≠ 0)
    (hErr : ∀ n ≥ N0, |(D n : ℝ) * ((A n : ℝ) * W + (B n : ℝ))| ≤ C1 * Real.exp (-α * (n : ℝ)))
    (hHt : ∀ n ≥ N0, |(D n : ℝ) * (A n : ℝ)| ≤ C2 * Real.exp (γ * (n : ℝ)))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hq_thr : Real.exp (α * (N0 : ℝ)) ≤ 2 * C1 * (q : ℝ)) :
    (2 * C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α))⁻¹ * (q : ℝ) ^ (-(1 + γ / α)) ≤
      |W - (p : ℝ) / (q : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have h2C1q_pos : 0 < 2 * C1 * (q : ℝ) := by positivity
  have hlog_ge : α * (N0 : ℝ) ≤ Real.log (2 * C1 * (q : ℝ)) := by
    rw [← Real.log_exp (α * (N0 : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hq_thr
  have hx_ge : (N0 : ℝ) ≤ Real.log (2 * C1 * (q : ℝ)) / α := by
    rw [le_div_iff₀ hα]; linarith
  have hx_nn : 0 ≤ Real.log (2 * C1 * (q : ℝ)) / α := le_trans (Nat.cast_nonneg N0) hx_ge
  set n : ℕ := Nat.ceil (Real.log (2 * C1 * (q : ℝ)) / α)
  have hn_ge_x : Real.log (2 * C1 * (q : ℝ)) / α ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < Real.log (2 * C1 * (q : ℝ)) / α + 1 := Nat.ceil_lt_add_one hx_nn
  have hn_ge_N0 : N0 ≤ n := by
    exact_mod_cast le_trans hx_ge hn_ge_x
  -- Obtain j ∈ {n, n + 1} with |a_j p + b_j q| ≥ 1
  obtain ⟨j, hj_mem, hform_ge⟩ :=
    exists_nonzero_form_of_casorati hDpos hInt hCas n p (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hj_bounds : n ≤ j ∧ j ≤ n + 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with rfl | rfl <;> omega
  have hj_N0 : N0 ≤ j := le_trans hn_ge_N0 hj_bounds.1
  -- Error bound at j: q * |D_j (A_j W + B_j)| ≤ 1 / 2
  have herr_j : (q : ℝ) * |(D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))| ≤ 1 / 2 := by
    have h1 := hErr j hj_N0
    have h2 : -α * (j : ℝ) ≤ -Real.log (2 * C1 * (q : ℝ)) := by
      have hjn : (n : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj_bounds.1
      have hαn : Real.log (2 * C1 * (q : ℝ)) ≤ (n : ℝ) * α := (div_le_iff₀ hα).mp hn_ge_x
      nlinarith
    have h3 : Real.exp (-α * (j : ℝ)) ≤ (2 * C1 * (q : ℝ))⁻¹ := by
      calc
        Real.exp (-α * (j : ℝ)) ≤ Real.exp (-Real.log (2 * C1 * (q : ℝ))) := Real.exp_le_exp.mpr h2
        _ = (Real.exp (Real.log (2 * C1 * (q : ℝ))))⁻¹ := Real.exp_neg _
        _ = (2 * C1 * (q : ℝ))⁻¹ := by rw [Real.exp_log h2C1q_pos]
    calc
      (q : ℝ) * |(D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))|
        ≤ (q : ℝ) * (C1 * Real.exp (-α * (j : ℝ))) := by gcongr
      _ ≤ (q : ℝ) * (C1 * (2 * C1 * (q : ℝ))⁻¹) := by gcongr
      _ = 1 / 2 := by field_simp [hC1.ne', hqpos.ne']
  -- Triangle inequality: 1/2 ≤ q * |D_j A_j| * |W - p/q|
  have htri : (1 : ℝ) / 2 ≤ (q : ℝ) * |(D j : ℝ) * (A j : ℝ)| * |W - (p : ℝ) / (q : ℝ)| := by
    have hsplit : ((D j : ℝ) * (A j : ℝ)) * (p : ℝ) + ((D j : ℝ) * (B j : ℝ)) * (q : ℝ) =
        (q : ℝ) * ((D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))) -
        (q : ℝ) * ((D j : ℝ) * (A j : ℝ)) * (W - (p : ℝ) / (q : ℝ)) := by
      field_simp [hqpos.ne']; ring
    have habs : |((D j : ℝ) * (A j : ℝ)) * (p : ℝ) + ((D j : ℝ) * (B j : ℝ)) * (q : ℝ)| ≤
        (q : ℝ) * |(D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))| +
        (q : ℝ) * |(D j : ℝ) * (A j : ℝ)| * |W - (p : ℝ) / (q : ℝ)| := by
      rw [hsplit]
      calc
        |(q : ℝ) * ((D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))) -
            (q : ℝ) * ((D j : ℝ) * (A j : ℝ)) * (W - (p : ℝ) / (q : ℝ))|
          ≤ |(q : ℝ) * ((D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ)))| +
            |(q : ℝ) * ((D j : ℝ) * (A j : ℝ)) * (W - (p : ℝ) / (q : ℝ))| := abs_sub _ _
        _ = (q : ℝ) * |(D j : ℝ) * ((A j : ℝ) * W + (B j : ℝ))| +
            (q : ℝ) * |(D j : ℝ) * (A j : ℝ)| * |W - (p : ℝ) / (q : ℝ)| := by
            rw [abs_mul (q : ℝ), abs_mul ((q : ℝ) * ((D j : ℝ) * (A j : ℝ))),
              abs_mul (q : ℝ), abs_of_pos hqpos]
    linarith
  -- Height bound at j: |D_j A_j| ≤ C2 * exp(2γ) * (2 C1)^{γ/α} * q^{γ/α}
  have hht_j : |(D j : ℝ) * (A j : ℝ)| ≤
      C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α) * (q : ℝ) ^ (γ / α) := by
    have hj_le : (j : ℝ) ≤ Real.log (2 * C1 * (q : ℝ)) / α + 2 := by
      have : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj_bounds.2
      linarith
    have harg : γ * (j : ℝ) ≤ (γ / α) * Real.log (2 * C1 * (q : ℝ)) + 2 * γ := by
      have hmul : γ * (j : ℝ) ≤ γ * (Real.log (2 * C1 * (q : ℝ)) / α + 2) :=
        mul_le_mul_of_nonneg_left hj_le hγ.le
      linarith [show γ * (Real.log (2 * C1 * (q : ℝ)) / α + 2) =
        (γ / α) * Real.log (2 * C1 * (q : ℝ)) + 2 * γ by ring]
    have hexp_eq : Real.exp ((γ / α) * Real.log (2 * C1 * (q : ℝ)) + 2 * γ) =
        Real.exp (2 * γ) * (2 * C1) ^ (γ / α) * (q : ℝ) ^ (γ / α) := by
      rw [Real.exp_add, mul_comm (γ / α), ← Real.rpow_def_of_pos h2C1q_pos,
        Real.mul_rpow (by positivity) hqpos.le]
      ring
    calc
      |(D j : ℝ) * (A j : ℝ)| ≤ C2 * Real.exp (γ * (j : ℝ)) := hHt j hj_N0
      _ ≤ C2 * Real.exp ((γ / α) * Real.log (2 * C1 * (q : ℝ)) + 2 * γ) := by gcongr
      _ = C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α) * (q : ℝ) ^ (γ / α) := by rw [hexp_eq]; ring
  -- Combine htri and hht_j
  set M : ℝ := 2 * C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α)
  have hMpos : 0 < M := by
    have : 0 < (2 * C1) ^ (γ / α) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hqpow_pos : 0 < (q : ℝ) ^ (1 + γ / α) := Real.rpow_pos_of_pos hqpos _
  have hprod : 1 ≤ M * (q : ℝ) ^ (1 + γ / α) * |W - (p : ℝ) / (q : ℝ)| := by
    have hqmul : (q : ℝ) * (q : ℝ) ^ (γ / α) = (q : ℝ) ^ (1 + γ / α) := by
      rw [Real.rpow_add hqpos, Real.rpow_one]
    have hstep : (q : ℝ) * |(D j : ℝ) * (A j : ℝ)| * |W - (p : ℝ) / (q : ℝ)| ≤
        (q : ℝ) * (C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α) * (q : ℝ) ^ (γ / α)) *
          |W - (p : ℝ) / (q : ℝ)| := by
      gcongr
    have heq : 2 * ((q : ℝ) * (C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α) * (q : ℝ) ^ (γ / α)) *
        |W - (p : ℝ) / (q : ℝ)|) =
        M * (q : ℝ) ^ (1 + γ / α) * |W - (p : ℝ) / (q : ℝ)| := by
      rw [← hqmul]; simp only [M]; ring
    linarith
  have hqneg : (q : ℝ) ^ (-(1 + γ / α)) = ((q : ℝ) ^ (1 + γ / α))⁻¹ :=
    Real.rpow_neg hqpos.le _
  rw [hqneg]
  have hdenom : 0 < M * (q : ℝ) ^ (1 + γ / α) := mul_pos hMpos hqpow_pos
  have hinv : M⁻¹ * ((q : ℝ) ^ (1 + γ / α))⁻¹ = (M * (q : ℝ) ^ (1 + γ / α))⁻¹ :=
    (mul_inv_rev _ _).symm.trans (by rw [mul_comm])
  rw [hinv]
  exact (inv_le_iff_one_le_mul₀' hdenom).mpr (by linarith)

/-- **General All-`q ≥ 1` Effective Irrationality Transfer Theorem** (`N₀ = 0`, `C₁ ≥ 1/2`):
holds for EVERY integer `p : ℤ` and EVERY positive integer `q ≥ 1`! -/
theorem effective_irrationality_transfer
    {W : ℝ} {A B : ℕ → ℚ} {D : ℕ → ℕ} {C1 C2 α γ : ℝ}
    (hC1_ge : (1 : ℝ) / 2 ≤ C1) (hC2 : 0 < C2) (hα : 0 < α) (hγ : 0 < γ)
    (hDpos : ∀ n, 0 < D n)
    (hInt : ∀ n, (∃ zA : ℤ, (D n : ℚ) * A n = (zA : ℚ)) ∧
                 (∃ zB : ℤ, (D n : ℚ) * B n = (zB : ℚ)))
    (hCas : ∀ n, A n * B (n + 1) - A (n + 1) * B n ≠ 0)
    (hErr : ∀ n, |(D n : ℝ) * ((A n : ℝ) * W + (B n : ℝ))| ≤ C1 * Real.exp (-α * (n : ℝ)))
    (hHt : ∀ n, |(D n : ℝ) * (A n : ℝ)| ≤ C2 * Real.exp (γ * (n : ℝ)))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (2 * C2 * Real.exp (2 * γ) * (2 * C1) ^ (γ / α))⁻¹ * (q : ℝ) ^ (-(1 + γ / α)) ≤
      |W - (p : ℝ) / (q : ℝ)| := by
  refine effective_irrationality_transfer_from_N0 (N0 := 0) (by linarith) hC2 hα hγ
    hDpos hInt hCas (fun n _ => hErr n) (fun n _ => hHt n) p hq ?_
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero]
  nlinarith

/-! ## 2. Elementary Calculus Bounds for `Real.log ((1 + t) / (1 - t))` -/

/-- Partial `artanh` Taylor sum `2 ∑_{k=0}^M t^{2k+1} / (2k+1)`. -/
noncomputable def artanhSum (M : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range (M + 1), t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private theorem hasDerivAt_artanhSum (M : ℕ) (x : ℝ) :
    HasDerivAt (artanhSum M) (2 * ∑ k ∈ Finset.range (M + 1), x ^ (2 * k)) x := by
  unfold artanhSum
  have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (M + 1), t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (∑ k ∈ Finset.range (M + 1), x ^ (2 * k)) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd := (hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1 : ℕ) : ℝ)
    refine hd.congr_deriv ?_
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    field_simp [hk]
  exact hsum.const_mul 2

private theorem geom_sum_even (M : ℕ) {x : ℝ} (hx : 1 - x ^ 2 ≠ 0) :
    ∑ k ∈ Finset.range (M + 1), x ^ (2 * k) = (1 - x ^ (2 * M + 2)) / (1 - x ^ 2) := by
  have hpow : ∀ k : ℕ, x ^ (2 * k) = (x ^ 2) ^ k := fun k => pow_mul x 2 k
  simp_rw [hpow]
  rw [geom_sum_eq (by intro h; apply hx; linarith)]
  have h2M : (x ^ 2) ^ (M + 1) = x ^ (2 * M + 2) := by rw [← pow_mul, mul_add, mul_one]
  rw [h2M]
  field_simp [hx, show x ^ 2 - 1 ≠ 0 by intro h; apply hx; linarith]
  ring

/-- Lower bound: for `0 ≤ t < 1`, `artanhSum M t ≤ log ((1 + t) / (1 - t))`. -/
theorem artanhSum_le_log (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    artanhSum M t ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - artanhSum M x
  have hderiv : ∀ x ∈ Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ (2 * M + 2) / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
      have h := (Real.hasDerivAt_log h1p.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
      simpa [Function.comp_def, one_div] using h
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 / (1 - x))) x := by
      have h := (Real.hasDerivAt_log h1m.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
      simpa [Function.comp_def, one_div] using h
    have hd3 := hasDerivAt_artanhSum M x
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    rw [geom_sum_even M h1sq]
    field_simp [h1p.ne', h1m.ne', h1sq]
    ring
  have hcont : ContinuousOn g (Icc 0 t) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hmem := interior_subset hx
        rw [(hderiv x hmem).deriv]
        have hx0 : 0 ≤ x := hmem.1
        have h1sq : 0 < 1 - x ^ 2 := by nlinarith [hmem.1, hmem.2]
        positivity)
  have h0 : g 0 = 0 := by
    simp [g, artanhSum]
  have hge : 0 ≤ g t := by
    rw [← h0]
    exact hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [g] at hge
  linarith

/-- Upper bound: for `0 ≤ t < 1`,
`log ((1 + t) / (1 - t)) ≤ artanhSum M t + 2 * t ^ (2 * M + 3) / ((2 * M + 3) * (1 - t ^ 2))`. -/
theorem log_le_artanhSum_add (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤
      artanhSum M t + 2 * t ^ (2 * M + 3) / (((2 * M + 3 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun x =>
    artanhSum M x + 2 * x ^ (2 * M + 3) / (((2 * M + 3 : ℕ) : ℝ) * (1 - t ^ 2)) -
      (Real.log (1 + x) - Real.log (1 - x))
  have h1tsq : 0 < 1 - t ^ 2 := by nlinarith
  have hderiv : ∀ x ∈ Icc (0 : ℝ) t,
      HasDerivAt g (2 * x ^ (2 * M + 2) / (1 - t ^ 2) - 2 * x ^ (2 * M + 2) / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hd1 := hasDerivAt_artanhSum M x
    have hd2 : HasDerivAt (fun u : ℝ => 2 * u ^ (2 * M + 3) / (((2 * M + 3 : ℕ) : ℝ) * (1 - t ^ 2)))
        (2 * x ^ (2 * M + 2) / (1 - t ^ 2)) x := by
      have hd := ((hasDerivAt_pow (2 * M + 3) x).const_mul 2).div_const
        (((2 * M + 3 : ℕ) : ℝ) * (1 - t ^ 2))
      refine hd.congr_deriv ?_
      have hsub : 2 * M + 3 - 1 = 2 * M + 2 := by omega
      have hne : ((2 * M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hsub]
      field_simp [hne, h1tsq.ne']
    have hd3 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
      have h := (Real.hasDerivAt_log h1p.ne').comp x ((hasDerivAt_id x).const_add (1 : ℝ))
      simpa [Function.comp_def, one_div] using h
    have hd4 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 / (1 - x))) x := by
      have h := (Real.hasDerivAt_log h1m.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
      simpa [Function.comp_def, one_div] using h
    refine ((hd1.add hd2).sub (hd3.sub hd4)).congr_deriv ?_
    rw [geom_sum_even M h1sq]
    field_simp [h1p.ne', h1m.ne', h1sq, h1tsq.ne']
    ring
  have hcont : ContinuousOn g (Icc 0 t) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hmem := interior_subset hx
        rw [(hderiv x hmem).deriv]
        have hx0 : 0 ≤ x := hmem.1
        have h1xsq : 0 < 1 - x ^ 2 := by nlinarith [hmem.1, hmem.2]
        have hle_sq : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hmem.1, hmem.2]
        have hdiv : 2 * x ^ (2 * M + 2) / (1 - x ^ 2) ≤ 2 * x ^ (2 * M + 2) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1tsq hle_sq
        linarith)
  have h0 : g 0 = 0 := by
    simp [g, artanhSum]
  have hge : 0 ≤ g t := by
    rw [← h0]
    exact hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [g] at hge
  linarith

/-! ## 3. Certified 13-Digit Real Enclosures for `log 2`, `λ = log(3 + 2√2)`, and `μ_{W₃}` -/

theorem log_two_bounds :
    (69314718055994 : ℝ) / 10 ^ 14 < Real.log 2 ∧ Real.log 2 < (69314718055995 : ℝ) / 10 ^ 14 := by
  have h2eq : (2 : ℝ) = ((1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9)) ^ 3 *
      ((1 + (3 : ℝ) / 253) / (1 - (3 : ℝ) / 253)) := by norm_num
  have hlog2 : Real.log 2 = 3 * Real.log ((1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9)) +
      Real.log ((1 + (3 : ℝ) / 253) / (1 - (3 : ℝ) / 253)) := by
    conv_lhs => rw [h2eq]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; rfl
  have h1_lo := artanhSum_le_log 6 (t := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have h1_hi := log_le_artanhSum_add 6 (t := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have h2_lo := artanhSum_le_log 3 (t := (3 : ℝ) / 253) (by norm_num) (by norm_num)
  have h2_hi := log_le_artanhSum_add 3 (t := (3 : ℝ) / 253) (by norm_num) (by norm_num)
  simp only [artanhSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1_lo h1_hi h2_lo h2_hi
  rw [hlog2]
  constructor <;> norm_num at h1_lo h1_hi h2_lo h2_hi ⊢ <;> linarith

theorem lambda_w3_bounds :
    (176274717403905 : ℝ) / 10 ^ 14 < Real.log (3 + 2 * Real.sqrt 2) ∧
    Real.log (3 + 2 * Real.sqrt 2) < (176274717403912 : ℝ) / 10 ^ 14 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set s : ℝ := (4 * Real.sqrt 2 - 5) / 7
  have hs_lo : (9383632135605 : ℝ) / 10 ^ 14 < s := by
    dsimp only [s]
    have h4s : (7 * (9383632135605 : ℝ) / 10 ^ 14 + 5) < 4 * Real.sqrt 2 := by
      have hsq_lt : (7 * (9383632135605 : ℝ) / 10 ^ 14 + 5) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
        nlinarith [hsq2]
      nlinarith
    linarith
  have hs_hi : s < (9383632135606 : ℝ) / 10 ^ 14 := by
    dsimp only [s]
    have h4s : 4 * Real.sqrt 2 < (7 * (9383632135606 : ℝ) / 10 ^ 14 + 5) := by
      have hsq_lt : (4 * Real.sqrt 2) ^ 2 < (7 * (9383632135606 : ℝ) / 10 ^ 14 + 5) ^ 2 := by
        nlinarith [hsq2]
      nlinarith
    linarith
  have hs_eq : (1 + s) / (1 - s) = (1 + Real.sqrt 2) / 2 := by
    have h1ms : 1 - s ≠ 0 := by linarith
    rw [div_eq_div_iff h1ms (by norm_num)]
    dsimp only [s]; nlinarith [hsq2]
  have h3eq : 3 + 2 * Real.sqrt 2 = (2 * ((1 + s) / (1 - s))) ^ 2 := by
    rw [hs_eq]
    have : 2 * ((1 + Real.sqrt 2) / 2) = 1 + Real.sqrt 2 := by ring
    rw [this]; nlinarith [hsq2]
  have hlam : Real.log (3 + 2 * Real.sqrt 2) =
      2 * Real.log 2 + 2 * Real.log ((1 + s) / (1 - s)) := by
    conv_lhs => rw [h3eq]
    rw [Real.log_pow, Real.log_mul (by norm_num) (by rw [hs_eq]; positivity)]
    push_cast; ring
  -- Monotonicity of log ((1 + u) / (1 - u)) on [0, 1)
  have hlog_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b < 1 →
      Real.log ((1 + a) / (1 - a)) ≤ Real.log ((1 + b) / (1 - b)) := by
    intro a b ha hab hb
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h_lo_s : artanhSum 6 ((9383632135605 : ℝ) / 10 ^ 14) ≤ Real.log ((1 + s) / (1 - s)) :=
    le_trans (artanhSum_le_log 6 (by norm_num) (by norm_num))
      (hlog_mono (by norm_num) hs_lo.le (by linarith))
  have h_hi_s : Real.log ((1 + s) / (1 - s)) ≤
      artanhSum 6 ((9383632135606 : ℝ) / 10 ^ 14) +
        2 * ((9383632135606 : ℝ) / 10 ^ 14) ^ (2 * 6 + 3) /
          (((2 * 6 + 3 : ℕ) : ℝ) * (1 - ((9383632135606 : ℝ) / 10 ^ 14) ^ 2)) :=
    le_trans (hlog_mono (by linarith) hs_hi.le (by norm_num))
      (log_le_artanhSum_add 6 (by norm_num) (by norm_num))
  simp only [artanhSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h_lo_s h_hi_s
  rcases log_two_bounds with ⟨hl2_lo, hl2_hi⟩
  rw [hlam]
  constructor <;> norm_num at h_lo_s h_hi_s ⊢ <;> linarith

/-- **Certified Unconditional Real Bound for the `W₃` Effective Irrationality Exponent:**
`λ = log(3 + 2√2)`, `δ = 3/2 - π / (4√3)` satisfy `0 < λ - δ` and
`1 + (λ + δ) / (λ - δ) < 4.9225204`. -/
theorem w3_exponent_lt :
    let lam := Real.log (3 + 2 * Real.sqrt 2)
    let delta := (3 : ℝ) / 2 - Real.pi / (4 * Real.sqrt 3)
    0 < lam - delta ∧ 1 + (lam + delta) / (lam - delta) < (49225204 : ℝ) / 10000000 := by
  dsimp only
  set lam := Real.log (3 + 2 * Real.sqrt 2)
  set delta := (3 : ℝ) / 2 - Real.pi / (4 * Real.sqrt 3)
  have hlam_lo : (176274717403905 : ℝ) / 10 ^ 14 < lam := lambda_w3_bounds.1
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1732050808 : ℝ) / 10 ^ 9 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt : (Real.sqrt 3) ^ 2 < ((1732050808 : ℝ) / 10 ^ 9) ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hdiv_gt : (3.14159265358979323846 : ℝ) / (4 * ((1732050808 : ℝ) / 10 ^ 9)) <
      Real.pi / (4 * Real.sqrt 3) := by
    calc
      (3.14159265358979323846 : ℝ) / (4 * ((1732050808 : ℝ) / 10 ^ 9))
        < Real.pi / (4 * ((1732050808 : ℝ) / 10 ^ 9)) :=
          div_lt_div_of_pos_right hpi_lo (by norm_num)
      _ < Real.pi / (4 * Real.sqrt 3) :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hdelta_hi : delta < (3 : ℝ) / 2 - (3.14159265358979323846 : ℝ) / (4 * ((1732050808 : ℝ) / 10 ^ 9)) := by
    dsimp only [delta]; linarith
  have hgap_pos : 0 < lam - delta := by norm_num at hdelta_hi; linarith
  refine ⟨hgap_pos, ?_⟩
  have hdiv_lt : (lam + delta) / (lam - delta) < (49225204 : ℝ) / 10000000 - 1 := by
    rw [div_lt_iff₀ hgap_pos]
    norm_num at hdelta_hi hlam_lo ⊢
    nlinarith
  linarith

/-! ## 4. End-to-End Effective Measure Instantiation for `W₃ = w3Integral 0` -/

/-- **End-to-End `W₃` Effective Irrationality Theorem (Connecting All 3 Modules):**
Given the Tier-B analytic growth bounds on the screened multiplier `w3DenBound n` (from
Bennett–Martin–O'Bryant–Rechnitzer explicit AP prime bounds) and on `|A_seq n|` (from Cauchy's
estimate) for `n ≥ N₀` with total slack `ε_d + ε_a` inside the margin `4.9225204 - μ_{W₃}`,
every rational `p / q` with `q` above the explicit threshold satisfies
`|W₃ - p / q| ≥ c · q^{-4.9225204}` for `W₃ = w3Integral 0 = 2^{-4/3} B(1/3, 1/3)`. -/
theorem w3_effective_measure_of_analytic_bounds
    {Cd Ca delta_eff lam_eff : ℝ} {N0 : ℕ}
    (hCd : 0 < Cd) (hCa : 0 < Ca)
    (hα : 0 < Real.log (3 + 2 * Real.sqrt 2) - delta_eff)
    (hγ : 0 < lam_eff + delta_eff)
    (hmu : 1 + (lam_eff + delta_eff) / (Real.log (3 + 2 * Real.sqrt 2) - delta_eff) ≤ (49225204 : ℝ) / 10000000)
    (hDen : ∀ n ≥ N0, (w3DenBound n : ℝ) ≤ Cd * Real.exp (delta_eff * (n : ℝ)))
    (hA : ∀ n ≥ N0, |(A_seq n : ℝ)| ≤ Ca * Real.exp (lam_eff * (n : ℝ)))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hq_thr : Real.exp ((Real.log (3 + 2 * Real.sqrt 2) - delta_eff) * (N0 : ℝ)) ≤
      2 * (Cd * w3Integral 0) * (q : ℝ)) :
    let α := Real.log (3 + 2 * Real.sqrt 2) - delta_eff
    let γ := lam_eff + delta_eff
    (2 * (Cd * Ca) * Real.exp (2 * γ) * (2 * (Cd * w3Integral 0)) ^ (γ / α))⁻¹ *
        (q : ℝ) ^ (-((49225204 : ℝ) / 10000000)) ≤
      |w3Integral 0 - (p : ℝ) / (q : ℝ)| := by
  dsimp only
  set lam := Real.log (3 + 2 * Real.sqrt 2)
  set α := lam - delta_eff
  set γ := lam_eff + delta_eff
  have hW0 : 0 < w3Integral 0 := w3Integral_pos 0
  have hErr : ∀ n ≥ N0,
      |(w3DenBound n : ℝ) * ((A_seq n : ℝ) * w3Integral 0 + (B_seq n : ℝ))| ≤
        (Cd * w3Integral 0) * Real.exp (-α * (n : ℝ)) := by
    intro n hn
    rw [← w3Integral_eq_linear_form n]
    have hpos_j : 0 < w3Integral n := w3Integral_pos n
    have hpos_d : (0 : ℝ) < (w3DenBound n : ℝ) := by exact_mod_cast w3DenBound_pos n
    rw [abs_of_pos (mul_pos hpos_d hpos_j)]
    have hdec := w3Integral_le_exp_decay n
    have hden := hDen n hn
    calc
      (w3DenBound n : ℝ) * w3Integral n
        ≤ (Cd * Real.exp (delta_eff * (n : ℝ))) * (w3Integral 0 * Real.exp (-lam * (n : ℝ))) :=
          mul_le_mul hden hdec hpos_j.le (by positivity)
      _ = (Cd * w3Integral 0) * (Real.exp (delta_eff * (n : ℝ)) * Real.exp (-lam * (n : ℝ))) := by ring
      _ = (Cd * w3Integral 0) * Real.exp (-α * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 2; dsimp only [α]; ring
  have hHt : ∀ n ≥ N0,
      |(w3DenBound n : ℝ) * (A_seq n : ℝ)| ≤ (Cd * Ca) * Real.exp (γ * (n : ℝ)) := by
    intro n hn
    have hpos_d : (0 : ℝ) ≤ (w3DenBound n : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_nonneg hpos_d]
    calc
      (w3DenBound n : ℝ) * |(A_seq n : ℝ)|
        ≤ (Cd * Real.exp (delta_eff * (n : ℝ))) * (Ca * Real.exp (lam_eff * (n : ℝ))) :=
          mul_le_mul (hDen n hn) (hA n hn) (abs_nonneg _) (by positivity)
      _ = (Cd * Ca) * (Real.exp (delta_eff * (n : ℝ)) * Real.exp (lam_eff * (n : ℝ))) := by ring
      _ = (Cd * Ca) * Real.exp (γ * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 2; dsimp only [γ]; ring
  have htr := effective_irrationality_transfer_from_N0 (W := w3Integral 0)
    (A := A_seq) (B := B_seq) (D := w3DenBound)
    (C1 := Cd * w3Integral 0) (C2 := Cd * Ca) (α := α) (γ := γ) (N0 := N0)
    (mul_pos hCd hW0) (mul_pos hCd hCa) hα hγ
    w3DenBound_pos w3DenBound_clears_A_and_B casorati_ne_zero hErr hHt p hq hq_thr
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow_le : (q : ℝ) ^ (-((49225204 : ℝ) / 10000000)) ≤ (q : ℝ) ^ (-(1 + γ / α)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hpre_nn : 0 ≤ (2 * (Cd * Ca) * Real.exp (2 * γ) * (2 * (Cd * w3Integral 0)) ^ (γ / α))⁻¹ := by
    have : 0 < (2 * (Cd * w3Integral 0)) ^ (γ / α) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  exact le_trans (mul_le_mul_of_nonneg_left hpow_le hpre_nn) htr

/-! ## 5. Certified All-`q ≥ 1` Apéry `ζ(3)` Effective Irrationality Bound -/

/-- Certified 14-term telescoping upper bound on `∑' n : ℕ, ((n + 1 : ℝ)^3)⁻¹ < 1.2020569033`. -/
private noncomputable def zeta3Tele (x : ℝ) : ℝ :=
  1 / (2 * x ^ 2) - 1 / (8 * x ^ 4) + 7 / (96 * x ^ 6)

private theorem zeta3_term_le_tele (n : ℕ) (hn : 15 ≤ n) :
    ((n : ℝ) ^ 3)⁻¹ ≤ zeta3Tele ((n : ℝ) - 1 / 2) - zeta3Tele ((n : ℝ) + 1 / 2) := by
  have hnR : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
  have h2 : (n : ℝ) + 1 / 2 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h2m : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h2p : 0 < 2 * (n : ℝ) + 1 := by linarith
  simp only [zeta3Tele]
  rw [← sub_nonneg]
  have hident :
      1 / (2 * ((n : ℝ) - 1 / 2) ^ 2) - 1 / (8 * ((n : ℝ) - 1 / 2) ^ 4) +
        7 / (96 * ((n : ℝ) - 1 / 2) ^ 6) -
      (1 / (2 * ((n : ℝ) + 1 / 2) ^ 2) - 1 / (8 * ((n : ℝ) + 1 / 2) ^ 4) +
        7 / (96 * ((n : ℝ) + 1 / 2) ^ 6)) - ((n : ℝ) ^ 3)⁻¹ =
      (7936 * (n : ℝ) ^ 6 - 432 * (n : ℝ) ^ 4 + 72 * (n : ℝ) ^ 2 - 3) /
        (3 * (n : ℝ) ^ 3 * (2 * (n : ℝ) - 1) ^ 6 * (2 * (n : ℝ) + 1) ^ 6) := by
    have h1eq : (n : ℝ) - 1 / 2 = (2 * (n : ℝ) - 1) / 2 := by ring
    have h2eq : (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 := by ring
    rw [h1eq, h2eq]
    field_simp [h2m.ne', h2p.ne', hn0]
    ring
  rw [hident]
  apply div_nonneg
  · have hn2 : (225 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn4 : (50625 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    nlinarith
  · positivity

theorem zeta3_series_lt :
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) < (12020569033 : ℝ) / 10 ^ 10 := by
  have hsum : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
    exact (summable_nat_add_iff 1).mpr h
  -- Bound partial sums ∑_{n=0}^{N-1} (n+1)^{-3} ≤ ∑_{n=0}^{13} (n+1)^{-3} + zeta3Tele(14.5)
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
        (∑ n ∈ Finset.range 14, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) + zeta3Tele (29 / 2) := by
    intro N
    by_cases hN : N ≤ 14
    · have hsub : Finset.range N ⊆ Finset.range 14 := Finset.range_mono hN
      have h1 : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          ∑ n ∈ Finset.range 14, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hT : 0 ≤ zeta3Tele (29 / 2) := by norm_num [zeta3Tele]
      linarith
    · push Not at hN
      have hsplit : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ =
          (∑ n ∈ Finset.range 14, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) +
          ∑ n ∈ Finset.Ico 14 N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        rw [← Finset.sum_range_add_sum_Ico _ hN.le]
      rw [hsplit]
      have htail : ∑ n ∈ Finset.Ico 14 N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ zeta3Tele (29 / 2) := by
        have h1 : ∑ n ∈ Finset.Ico 14 N, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
            ∑ n ∈ Finset.Ico 14 N,
              (zeta3Tele (((n + 1 : ℕ) : ℝ) - 1 / 2) - zeta3Tele (((n + 1 : ℕ) : ℝ) + 1 / 2)) :=
          Finset.sum_le_sum fun n hn => zeta3_term_le_tele (n + 1) (by
            have := (Finset.mem_Ico.mp hn).1; omega)
        -- Telescope the RHS
        have htele : ∀ k : ℕ, 14 ≤ k →
            ∑ n ∈ Finset.Ico 14 k,
              (zeta3Tele (((n + 1 : ℕ) : ℝ) - 1 / 2) - zeta3Tele (((n + 1 : ℕ) : ℝ) + 1 / 2)) =
            zeta3Tele (29 / 2) - zeta3Tele ((k : ℝ) + 1 / 2) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => simp; norm_num
          | succ m hm ihm =>
            rw [Finset.sum_Ico_succ_top hm, ihm]
            push_cast
            have hstep : ((m : ℝ) + 1 - 1 / 2) = (m : ℝ) + 1 / 2 := by ring
            have hstep2 : ((m : ℝ) + 1 + 1 / 2) = (m : ℝ) + 1 + 1 / 2 := by ring
            rw [hstep, hstep2]; ring
        have hTN : 0 ≤ zeta3Tele ((N : ℝ) + 1 / 2) := by
          have hN1 : (14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.le
          simp only [zeta3Tele]
          have hpos1 : 0 < (N : ℝ) + 1 / 2 := by linarith
          have h12 : 1 / (8 * ((N : ℝ) + 1 / 2) ^ 4) ≤ 1 / (2 * ((N : ℝ) + 1 / 2) ^ 2) := by
            apply one_div_le_one_div_of_le (by positivity)
            have hx2 : (1 : ℝ) ≤ ((N : ℝ) + 1 / 2) ^ 2 := by nlinarith
            nlinarith [sq_nonneg ((N : ℝ) + 1 / 2)]
          have h3 : 0 ≤ 7 / (96 * ((N : ℝ) + 1 / 2) ^ 6) := by positivity
          linarith
        rw [htele N hN.le] at h1
        linarith
      linarith
  have htsum_le : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
      (∑ n ∈ Finset.range 14, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) + zeta3Tele (29 / 2) :=
    hsum.tsum_le_of_sum_range_le hpart
  have hnum : (∑ n ∈ Finset.range 14, (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) + zeta3Tele (29 / 2) <
      (12020569033 : ℝ) / 10 ^ 10 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zeta3Tele]
    norm_num
  linarith

/-- Certified real inequalities for Apéry `ζ(3)` with Rosser–Schoenfeld constant `u = 1.03883`:
1. `1 + h < 17.2393978922` (hence `< 17.239398`),
2. `[4 H² (4 z3)^h]⁻¹ > 3.578983 × 10⁻¹⁸` whenever `z3 ≤ 1.2020569033`. -/
theorem apery_zeta3_constants_certified {z3 : ℝ} (hz3_pos : 0 < z3)
    (hz3_ub : z3 ≤ (12020569033 : ℝ) / 10 ^ 10) :
    let u : ℝ := 103883 / 100000
    let α := 2 * Real.log (3 + 2 * Real.sqrt 2) - 3 * u
    let γ := 2 * Real.log (3 + 2 * Real.sqrt 2) + 3 * u
    0 < α ∧
    1 + γ / α < (172393978922 : ℝ) / 10 ^ 10 ∧
    (3578983 : ℝ) / 10 ^ 24 < (4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α))⁻¹ := by
  dsimp only
  set u : ℝ := 103883 / 100000
  set lam := Real.log (3 + 2 * Real.sqrt 2)
  set α := 2 * lam - 3 * u
  set γ := 2 * lam + 3 * u
  rcases lambda_w3_bounds with ⟨hlam_lo, hlam_hi⟩
  rcases log_two_bounds with ⟨hl2_lo, hl2_hi⟩
  have hα_lo : (2 * (176274717403905 : ℝ) / 10 ^ 14 - 3 * u) < α := by
    dsimp only [α]; linarith
  have hα_pos : 0 < α := by norm_num [u] at hα_lo; linarith
  have hγ_hi : γ < (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) := by
    dsimp only [γ]; linarith
  have hh_hi : γ / α < (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) /
      (2 * (176274717403905 : ℝ) / 10 ^ 14 - 3 * u) := by
    calc
      γ / α < (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) / α :=
        div_lt_div_of_pos_right hγ_hi hα_pos
      _ < (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) /
          (2 * (176274717403905 : ℝ) / 10 ^ 14 - 3 * u) :=
        div_lt_div_of_pos_left (by norm_num [u]) (by norm_num [u]) hα_lo
  have hkappa : 1 + γ / α < (172393978922 : ℝ) / 10 ^ 10 := by
    have hnum : 1 + (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) /
        (2 * (176274717403905 : ℝ) / 10 ^ 14 - 3 * u) < (172393978922 : ℝ) / 10 ^ 10 := by
      norm_num [u]
    linarith
  refine ⟨hα_pos, hkappa, ?_⟩
  -- Compare logs: log(4 * exp(2γ) * (4 z3)^{γ/α}) < log(10^24 / 3578983)
  have hden_pos : 0 < 4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α) := by
    have : 0 < (4 * z3) ^ (γ / α) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hgoal_iff : (3578983 : ℝ) / 10 ^ 24 < (4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α))⁻¹ ↔
      4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α) < (10 ^ 24 : ℝ) / 3578983 := by
    rw [← one_div, div_lt_div_iff₀ (by norm_num) hden_pos, lt_div_iff₀ (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [hgoal_iff]
  refine (Real.log_lt_log_iff hden_pos (by positivity)).mp ?_
  -- Upper bound on log(z3) ≤ log(12020569033 / 10^10)
  have hlogz3_hi : Real.log z3 < (7361367027 : ℝ) / 40000000000 := by
    have h1 : Real.log z3 ≤ Real.log ((12020569033 : ℝ) / 10 ^ 10) :=
      Real.log_le_log hz3_pos hz3_ub
    have h2 : (12020569033 : ℝ) / 10 ^ 10 ≤
        (1 + (917582571 : ℝ) / 10 ^ 10) / (1 - (917582571 : ℝ) / 10 ^ 10) := by norm_num
    have h3 : Real.log ((12020569033 : ℝ) / 10 ^ 10) ≤
        Real.log ((1 + (917582571 : ℝ) / 10 ^ 10) / (1 - (917582571 : ℝ) / 10 ^ 10)) :=
      Real.log_le_log (by norm_num) h2
    have h4 := log_le_artanhSum_add 5 (t := (917582571 : ℝ) / 10 ^ 10) (by norm_num) (by norm_num)
    simp only [artanhSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h4
    norm_num at h4; linarith
  -- Lower bound on log(10^24 / 3578983) = 58 * log 2 - log(3578983 * 2^58 / 10^24)
  have hlogrhs_lo : 58 * ((69314718055994 : ℝ) / 10 ^ 14) - (7770870113 : ℝ) / 250000000000 <
      Real.log ((10 ^ 24 : ℝ) / 3578983) := by
    set r : ℝ := (3578983 : ℝ) * 2 ^ 58 / 10 ^ 24
    have hreq : (10 ^ 24 : ℝ) / 3578983 = (2 : ℝ) ^ 58 / r := by
      dsimp only [r]; field_simp
    have hr_log : Real.log ((10 ^ 24 : ℝ) / 3578983) = 58 * Real.log 2 - Real.log r := by
      rw [hreq, Real.log_div (by positivity) (by dsimp only [r]; positivity), Real.log_pow]
      push_cast; rfl
    have hr_le : r ≤ (1 + (15540489 : ℝ) / 10 ^ 9) / (1 - (15540489 : ℝ) / 10 ^ 9) := by
      dsimp only [r]; norm_num
    have hlogr_hi : Real.log r < (7770870113 : ℝ) / 250000000000 := by
      have h1 : Real.log r ≤ Real.log ((1 + (15540489 : ℝ) / 10 ^ 9) / (1 - (15540489 : ℝ) / 10 ^ 9)) :=
        Real.log_le_log (by dsimp only [r]; positivity) hr_le
      have h2 := log_le_artanhSum_add 4 (t := (15540489 : ℝ) / 10 ^ 9) (by norm_num) (by norm_num)
      simp only [artanhSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
      norm_num at h2; linarith
    rw [hr_log]; linarith
  -- Expand LHS log
  have hlhs_eq : Real.log (4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α)) =
      2 * γ + 2 * (γ / α + 1) * Real.log 2 + (γ / α) * Real.log z3 := by
    have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) hz3_pos.ne', h4eq, Real.log_pow]
    push_cast; ring
  rw [hlhs_eq]
  have hh_pos : 0 < γ / α := div_pos (by dsimp only [γ]; norm_num [u] at hlam_lo ⊢; linarith) hα_pos
  set H_hi : ℝ := (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) /
    (2 * (176274717403905 : ℝ) / 10 ^ 14 - 3 * u)
  have h1 : 2 * (γ / α + 1) * Real.log 2 < 2 * (H_hi + 1) * ((69314718055995 : ℝ) / 10 ^ 14) := by
    have hpos1 : 0 < γ / α + 1 := by linarith
    have hpos2 : 0 < Real.log 2 := by linarith
    nlinarith
  have h2 : (γ / α) * Real.log z3 < H_hi * ((7361367027 : ℝ) / 40000000000) := by
    have hpos_r : (0 : ℝ) < (7361367027 : ℝ) / 40000000000 := by norm_num
    nlinarith
  have hnum_final :
      2 * (2 * (176274717403912 : ℝ) / 10 ^ 14 + 3 * u) +
      2 * (H_hi + 1) * ((69314718055995 : ℝ) / 10 ^ 14) +
      H_hi * ((7361367027 : ℝ) / 40000000000) <
      58 * ((69314718055994 : ℝ) / 10 ^ 14) - (7770870113 : ℝ) / 250000000000 := by
    dsimp only [H_hi, u]; norm_num
  linarith

/-- **Explicit All-`q ≥ 1` Apéry `ζ(3)` Effective Irrationality Bound:**
Combines `effective_irrationality_transfer` and `apery_zeta3_constants_certified`:
for EVERY integer `p : ℤ` and EVERY positive integer `q ≥ 1`,
`|z3 - p / q| ≥ (3578983 / 10^24) * q^{-(172393978922 / 10^10)}`
(and in particular `≥ 3.578983 × 10⁻¹⁸ · q^{-17.239398}`). -/
theorem apery_zeta3_all_q_effective_bound
    {z3 : ℝ} {A B : ℕ → ℚ} {D : ℕ → ℕ}
    (hz3_lo : 1 ≤ z3) (hz3_ub : z3 ≤ (12020569033 : ℝ) / 10 ^ 10)
    (hDpos : ∀ n, 0 < D n)
    (hInt : ∀ n, (∃ zA : ℤ, (D n : ℚ) * A n = (zA : ℚ)) ∧
                 (∃ zB : ℤ, (D n : ℚ) * B n = (zB : ℚ)))
    (hCas : ∀ n, A n * B (n + 1) - A (n + 1) * B n ≠ 0)
    (hErr : ∀ n, |(D n : ℝ) * ((A n : ℝ) * z3 + (B n : ℝ))| ≤
      (2 * z3) * Real.exp (-(2 * Real.log (3 + 2 * Real.sqrt 2) - 3 * ((103883 : ℝ) / 100000)) * (n : ℝ)))
    (hHt : ∀ n, |(D n : ℝ) * (A n : ℝ)| ≤
      2 * Real.exp ((2 * Real.log (3 + 2 * Real.sqrt 2) + 3 * ((103883 : ℝ) / 100000)) * (n : ℝ)))
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (3578983 : ℝ) / 10 ^ 24 * (q : ℝ) ^ (-((172393978922 : ℝ) / 10 ^ 10)) ≤
      |z3 - (p : ℝ) / (q : ℝ)| ∧
    (3578983 : ℝ) / 10 ^ 24 * (q : ℝ) ^ (-((17239398 : ℝ) / 10 ^ 6)) ≤
      |z3 - (p : ℝ) / (q : ℝ)| := by
  set u : ℝ := 103883 / 100000
  set α := 2 * Real.log (3 + 2 * Real.sqrt 2) - 3 * u
  set γ := 2 * Real.log (3 + 2 * Real.sqrt 2) + 3 * u
  rcases apery_zeta3_constants_certified (by linarith) hz3_ub with ⟨hα_pos, hkappa, hpref⟩
  have hγ_pos : 0 < γ := by
    have := lambda_w3_bounds.1
    dsimp only [γ, u]; linarith
  have htr := effective_irrationality_transfer (W := z3) (A := A) (B := B) (D := D)
    (C1 := 2 * z3) (C2 := 2) (α := α) (γ := γ)
    (by linarith) (by norm_num) hα_pos hγ_pos hDpos hInt hCas hErr hHt p hq
  have htr_simp : (4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α))⁻¹ * (q : ℝ) ^ (-(1 + γ / α)) ≤
      |z3 - (p : ℝ) / (q : ℝ)| := by
    convert htr using 2; ring
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow1 : (q : ℝ) ^ (-((172393978922 : ℝ) / 10 ^ 10)) ≤ (q : ℝ) ^ (-(1 + γ / α)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by dsimp only [α, γ, u] at hkappa ⊢; linarith)
  have hpow2 : (q : ℝ) ^ (-((17239398 : ℝ) / 10 ^ 6)) ≤
      (q : ℝ) ^ (-((172393978922 : ℝ) / 10 ^ 10)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hsharp : (3578983 : ℝ) / 10 ^ 24 * (q : ℝ) ^ (-((172393978922 : ℝ) / 10 ^ 10)) ≤
      |z3 - (p : ℝ) / (q : ℝ)| := by
    calc
      (3578983 : ℝ) / 10 ^ 24 * (q : ℝ) ^ (-((172393978922 : ℝ) / 10 ^ 10))
        ≤ (4 * Real.exp (2 * γ) * (4 * z3) ^ (γ / α))⁻¹ * (q : ℝ) ^ (-(1 + γ / α)) :=
          mul_le_mul hpref.le hpow1 (Real.rpow_nonneg hqpos.le _)
            (le_trans (by norm_num) hpref.le)
      _ ≤ |z3 - (p : ℝ) / (q : ℝ)| := htr_simp
  refine ⟨hsharp, le_trans ?_ hsharp⟩
  exact mul_le_mul_of_nonneg_left hpow2 (by norm_num)

end W3EffectiveTransfer

#print axioms W3EffectiveTransfer.exists_nonzero_form_of_casorati
#print axioms W3EffectiveTransfer.effective_irrationality_transfer_from_N0
#print axioms W3EffectiveTransfer.effective_irrationality_transfer
#print axioms W3EffectiveTransfer.artanhSum_le_log
#print axioms W3EffectiveTransfer.log_le_artanhSum_add
#print axioms W3EffectiveTransfer.log_two_bounds
#print axioms W3EffectiveTransfer.lambda_w3_bounds
#print axioms W3EffectiveTransfer.w3_exponent_lt
#print axioms W3EffectiveTransfer.w3_effective_measure_of_analytic_bounds
#print axioms W3EffectiveTransfer.zeta3_series_lt
#print axioms W3EffectiveTransfer.apery_zeta3_constants_certified
#print axioms W3EffectiveTransfer.apery_zeta3_all_q_effective_bound
