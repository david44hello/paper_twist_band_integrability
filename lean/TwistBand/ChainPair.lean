-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem pair_bound (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : size q D b) (hg : size q G c) :
    ‖pair q D G‖ ≤ q*b*c := by
  unfold pair
  calc
    ‖∑ j ∈ Finset.range q, star (D j) * G j‖
        ≤ ∑ j ∈ Finset.range q, ‖star (D j) * G j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range q, ‖D j‖ * ‖G j‖ := by
      simp only [norm_mul, norm_star]
    _ ≤ q*b*c := size_cross hb hc hd hg

end Chain

end TwistBand
