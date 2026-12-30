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
theorem scale_output (hQ : 0 < Q) (hs : s = 1/(Q:ℝ)) (η e b : ℝ) (K : ℕ) :
    Projected.outputCost K Q η*(s^3*e) = output η⁻¹ K*s^2*e ∧
    Projected.outputCost K Q η*(b*s^2*e) = output η⁻¹ K*b*s*e := by
  have hQ' : (Q : ℝ) ≠ 0 := by positivity
  have hQs : (Q : ℝ) * s = 1 := by
    rw [hs, one_div, mul_inv_cancel₀ hQ']
  have hcost : Projected.outputCost K Q η = output η⁻¹ K * (Q : ℝ) := by
    simp [Projected.outputCost, output, div_eq_mul_inv] <;> ring
  rw [hcost]
  constructor
  · calc
      output η⁻¹ K * (Q : ℝ) * (s^3*e) =
          output η⁻¹ K * s^2 * e * ((Q : ℝ) * s) := by ring
      _ = output η⁻¹ K * s^2 * e := by rw [hQs, mul_one]
  · calc
      output η⁻¹ K * (Q : ℝ) * (b*s^2*e) =
          output η⁻¹ K * b * s * e * ((Q : ℝ) * s) := by ring
      _ = output η⁻¹ K * b * s * e := by rw [hQs, mul_one]

end Joint.Charges

end TwistBand
