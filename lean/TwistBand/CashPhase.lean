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
theorem phase_scale (hs : 0 < s) (η M k : ℝ) :
    Slab.cost M k s (η*s) = phaseCost M η⁻¹ k := by
  have hscale : s / (η*s) = η⁻¹ := by
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  unfold Slab.cost phaseCost
  rw [hscale]

end Joint.Charges

end TwistBand
