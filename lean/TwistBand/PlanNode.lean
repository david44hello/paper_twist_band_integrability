-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {p q N B j C : ℕ} {P M e h u δ s a v b x y k z Y : ℝ}
theorem narrow_radius (hδ : 0 < δ) (hd : 1000*δ < a) (h1 : a ≤ 1)
    (hv : δ⁻¹ ≤ P) : 100*radius P ≤ δ := by
  have hP : 0 < P := lt_of_lt_of_le (inv_pos.mpr hδ) hv
  have hi : P⁻¹ ≤ δ := by
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (inv_pos.mpr hδ) hv
  have hr : radius P ≤ δ^2 := by
    unfold radius
    rw [pow_two, pow_two]
    exact mul_le_mul hi hi (inv_pos.mpr hP).le hδ.le
  have hs : 100 * δ ≤ 1 := by linarith
  calc
    100 * radius P ≤ 100 * δ^2 :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = 100 * δ * δ := by ring
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hs hδ.le
    _ = δ := one_mul δ

end Tilt.Price

end TwistBand
