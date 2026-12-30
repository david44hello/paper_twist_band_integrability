-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem test_compare {J : Finset ℤ} {x c : ℝ} {F G : ℤ → ℂ}
    (hx : 0 ≤ x) (hc : 0 ≤ c) (h₁ : ∑ n ∈ J, ‖G n‖^2 ≤ x^2)
    (h₂ : ∑ n ∈ J, ‖F n - G n‖^2 ≤ c^2) :
    ∑ n ∈ J, ‖F n‖^2 ≤ (2*(x+c))^2 := by
  calc
    ∑ n ∈ J, ‖F n‖^2
        ≤ ∑ n ∈ J, 2 * (‖G n‖^2 + ‖F n - G n‖^2) := by
          refine Finset.sum_le_sum ?_
          intro n _
          have h : ‖F n‖ ≤ ‖F n - G n‖ + ‖G n‖ := by
            simpa only [sub_add_cancel] using norm_add_le (F n - G n) (G n)
          calc
            ‖F n‖^2 ≤ (‖F n - G n‖ + ‖G n‖)^2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
            _ ≤ 2 * (‖G n‖^2 + ‖F n - G n‖^2) := by
              linarith only [sq_nonneg (‖F n - G n‖ - ‖G n‖)]
    _ = 2 * ((∑ n ∈ J, ‖G n‖^2) + (∑ n ∈ J, ‖F n - G n‖^2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (x^2 + c^2) :=
          mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ ≤ (2*(x+c))^2 := by
          linarith only [sq_nonneg x, sq_nonneg c, mul_nonneg hx hc]

end Testing

end TwistBand
