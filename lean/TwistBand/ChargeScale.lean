-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem sample_scale (hs : 0 < s) (he : 0 < e) (hη : 0 < η) (he' : η ≤ 1) :
    s^2*e ≤ (η^3*s)^2*(e*(η⁻¹)^9) ∧
    s^3*e ≤ (η^3*s)^3*(e*(η⁻¹)^9) := by
  have hcancel : η^9 * (η⁻¹)^9 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hη.ne', one_pow]
  have hpow : η^9 ≤ η^6 :=
    pow_le_pow_of_le_one hη.le he' (by decide)
  constructor
  · calc
      s^2*e = s^2*e * (η^9 * (η⁻¹)^9) := by rw [hcancel, mul_one]
      _ ≤ s^2*e * (η^6 * (η⁻¹)^9) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = (η^3*s)^2*(e*(η⁻¹)^9) := by ring
  · apply le_of_eq
    calc
      s^3*e = s^3*e * (η^9 * (η⁻¹)^9) := by rw [hcancel, mul_one]
      _ = (η^3*s)^3*(e*(η⁻¹)^9) := by ring

end Joint.Charges

end TwistBand
