-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem size_add (hd : size q D b) (hf : size q F c)
    (hcross : ∑ j ∈ Finset.range q, ‖D j‖*‖F j‖ ≤ q*b*c) :
    size q (D+F) (b+c) := by
  unfold size at hd hf ⊢
  calc
    (∑ j ∈ Finset.range q, ‖(D + F) j‖ ^ 2) ≤
        ∑ j ∈ Finset.range q,
          (‖D j‖ ^ 2 + 2 * (‖D j‖ * ‖F j‖) + ‖F j‖ ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro j _
      rw [Pi.add_apply]
      calc
        ‖D j + F j‖ ^ 2 ≤ (‖D j‖ + ‖F j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ = _ := by ring
    _ ≤ (q : ℝ) * b ^ 2 + 2 * ((q : ℝ) * b * c) + (q : ℝ) * c ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add hd
        (mul_le_mul_of_nonneg_left hcross (by norm_num))) hf
    _ = (q : ℝ) * (b + c) ^ 2 := by ring

end Chain

end TwistBand
