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
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem local_fit (hP : 2 ≤ P) (hδ : 0 < δ) (hv : δ⁻¹ ≤ P) :
    0 < radius P ∧ radius P ≤ δ ∧ 0 < disk P ∧ disk P ≤ radius P/16 ∧
    radius P ^3 * (e*P^6) = e := by
  unfold disk radius
  have hP0 : 0 < P := by linarith
  have hi : 0 < P⁻¹ := inv_pos.mpr hP0
  have hi1 : P⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hP0]
    linarith
  have hid : P⁻¹ ≤ δ := by
    rw [← one_div, div_le_iff₀ hδ] at hv
    rw [← one_div, div_le_iff₀ hP0]
    simpa only [mul_comm] using hv
  have hsq : (P⁻¹)^2 ≤ P⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right hi.le hi1
  have hsq1 : (P⁻¹)^2 ≤ 1 := hsq.trans hi1
  have hsq2 : ((P⁻¹)^2)^2 ≤ (P⁻¹)^2 := by
    rw [sq ((P⁻¹)^2)]
    exact mul_le_of_le_one_right (sq_nonneg _) hsq1
  refine ⟨by positivity, hsq.trans hid, by positivity, ?_, ?_⟩
  · linarith only [hsq2, sq_nonneg (P⁻¹)]
  · rw [← pow_mul, inv_pow]
    change (P ^ 6)⁻¹ * (e * P ^ 6) = e
    rw [mul_comm e, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hP0.ne'), one_mul]

end Tilt.Price

end TwistBand
