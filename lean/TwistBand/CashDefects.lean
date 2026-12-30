-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChargeGlobal
public import TwistBand.TestTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem scale_defects (hs : 0 < s) (he : 0 < e) (hB : 0 ≤ B)
    (ht : Real.exp (-(η*s)*((K*Q:ℕ):ℝ)) ≤ e) :
    Projected.errorCost (η*s) (K*Q) (s^3*e) K (b*s^3*e^2) ≤ first K b*s^3*e^2 ∧
    2 * Projected.errorCost (η*s) (K*Q) (B*s^2*e) K (z*s^2*e^2) ≤
      second K B z * s^2 * e^2 := by
  have htail (a d : ℝ) (ha : 0 ≤ a) :
      3 * Real.exp (-(η*s)*((K*Q:ℕ):ℝ)) * a + d ≤ 3 * e * a + d := by
    gcongr
  have h₁ := htail (s^3*e) (poles K * (b*s^3*e^2)) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (htail (B*s^2*e) (poles K * (z*s^2*e^2)) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)
  unfold Projected.errorCost Projected.subtractionBound first second
  unfold poles at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  constructor
  · convert h₁ using 1 <;> ring
  · convert h₂ using 1 <;> ring

end Joint.Charges

end TwistBand
