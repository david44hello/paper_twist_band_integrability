-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem size_cross (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : size q D b) (hf : size q F c) :
    ∑ j ∈ Finset.range q, ‖D j‖*‖F j‖ ≤ q*b*c := by
  unfold size at hd hf
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (∑ j ∈ Finset.range q, ‖D j‖ * ‖F j‖) ^ 2
        ≤ (∑ j ∈ Finset.range q, ‖D j‖ ^ 2) *
          (∑ j ∈ Finset.range q, ‖F j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range q)
        (fun j => ‖D j‖) (fun j => ‖F j‖)
    _ ≤ ((q : ℝ) * b ^ 2) * ((q : ℝ) * c ^ 2) :=
      mul_le_mul hd hf (by positivity) (by positivity)
    _ = ((q : ℝ) * b * c) ^ 2 := by ring

end Chain

end TwistBand
