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
open Testing Disk Projected in
theorem scale_comparison (hQ : 0 < Q) (hs : s = 1/(Q:ℝ)) (he : 0 < e)
    (hg : 0 ≤ g) (hM : 1 ≤ M)
    (ht : Real.exp (-(η*s)*((K*Q:ℕ):ℝ)) ≤ e) :
    M*Testing.fullCost K Q η (η*s) (x*s^2*e^2) (b*s^3*e^2) (g*s^2*e) ≤
      compared M η⁻¹ K x b g * s^2 * e^2 := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hQs : (Q : ℝ) * s = 1 := by
    rw [hs, one_div, mul_inv_cancel₀ (by positivity : (Q : ℝ) ≠ 0)]
  unfold Testing.fullCost
  calc
    _ ≤ M * (2 * (Testing.compareCost K Q η (x*s^2*e^2) (b*s^3*e^2) +
          3 * e * (2 * (g*s^2*e)))) := by
      gcongr <;> exact ht
    _ = M * (2 * (2 * (x + divisor η⁻¹ K * b * ((Q : ℝ) * s)) +
          3 * (2*g))) * s^2 * e^2 := by
      simp only [Testing.compareCost, penalty, divisor, div_eq_mul_inv]
      try push_cast
      ring
    _ = compared M η⁻¹ K x b g * s^2 * e^2 := by
      simp only [hQs, mul_one, compared]

end Joint.Charges

end TwistBand
