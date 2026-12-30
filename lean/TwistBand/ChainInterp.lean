-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem line_inside (hr : 0 < r) (hD : fixed q D) (hG : fixed q G)
    (hg : size q G r) (hb : 0 < b) (hb' : b ≤ 2*r) (hh : size q (D-G) b)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0:ℂ) (1+r/b)) :
    fixed q (interp D G z) ∧ size q (interp D G z) (4*r) := by
  constructor
  · constructor
    · change (∑ j ∈ Finset.range q, (G j + z * (D j - G j))) = 0
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change total q G + z * (total q D - total q G) = 0
      simp only [hD.1, hG.1, sub_self, mul_zero, add_zero]
    · intro j hj
      simp [interp, hD.2 j hj, hG.2 j hj]
  · have hscale : size q (z • (D-G)) (‖z‖ * b) := by
      refine hh.scale (norm_nonneg z) ?_
      intro j _
      change ‖z * (D-G) j‖ ≤ ‖z‖ * ‖(D-G) j‖
      exact (norm_mul z ((D-G) j)).le
    have hz' : ‖z‖ ≤ 1 + r/b := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hzb := mul_le_mul_of_nonneg_right hz' hb.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hb.ne'] at hzb
    have hnonneg := mul_nonneg (norm_nonneg z) hb.le
    unfold interp
    apply (hg.plus hscale hr.le hnonneg).mono (add_nonneg hr.le hnonneg)
    linarith only [hzb, hb']

end Chain

end TwistBand
