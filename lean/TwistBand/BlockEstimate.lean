-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Grid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Divisors

theorem exponential_block (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k : ℕ,
      Real.exp (-2*η*k) * ((k : ℝ)+1)^B ≤ C * (η⁻¹)^(B+2) / ((k : ℝ)+1)^2 := by
  have hf : 0 < ((B + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (B + 2)
  refine ⟨Real.exp 1 * ((B + 2).factorial : ℝ),
    mul_pos (Real.exp_pos 1) hf, ?_⟩
  intro η hη hη₁ k
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hx : 0 ≤ η * ((k : ℝ) + 1) := (mul_pos hη hk).le
  have hp : (η * ((k : ℝ) + 1)) ^ (B + 2) / ((B + 2).factorial : ℝ) ≤
      Real.exp (η * ((k : ℝ) + 1)) := by
    apply Real.pow_div_factorial_le_exp
    exact hx
  have he : Real.exp (-2 * η * k) * Real.exp (η * ((k : ℝ) + 1)) ≤
      Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ (k : ℝ) by positivity)]
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hk 2)).mpr
  apply (le_div_iff₀ (pow_pos hη (B + 2))).mpr
  calc
    _ = Real.exp (-2 * η * k) * (η * ((k : ℝ) + 1)) ^ (B + 2) := by
      rw [mul_pow, pow_add ((k : ℝ) + 1) B 2]
      ring
    _ ≤ Real.exp (-2 * η * k) *
        (Real.exp (η * ((k : ℝ) + 1)) * ((B + 2).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp hp) (Real.exp_pos _).le
    _ ≤ Real.exp 1 * ((B + 2).factorial : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he hf.le

end TwistBand
