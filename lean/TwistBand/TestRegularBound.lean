-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem nonsingular_sum (J : Finset ℤ) (F M : ℤ → ℂ) {A : ℝ}
    (hs : (∑ n ∈ J, (‖M n‖^2)⁻¹) ≤ A) (hb : 0 ≤ b) (hf : ∀ n ∈ J, ‖F n‖ ≤ 2*b) :
    (∑ n ∈ J, ‖F n / M n‖^2) ≤ A*(2*b)^2 := by
  calc
    (∑ n ∈ J, ‖F n / M n‖^2) ≤
        ∑ n ∈ J, (‖M n‖^2)⁻¹ * (2*b)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_div, div_pow, div_eq_mul_inv, mul_comm (‖F n‖^2)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2)
        (inv_nonneg.mpr (sq_nonneg _))
    _ = (∑ n ∈ J, (‖M n‖^2)⁻¹) * (2*b)^2 := by
      rw [Finset.sum_mul]
    _ ≤ A*(2*b)^2 := by
      exact mul_le_mul_of_nonneg_right hs
        (pow_nonneg (mul_nonneg (by norm_num) hb) 2)

end Testing

end TwistBand
