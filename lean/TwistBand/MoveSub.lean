-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestL2Add
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
theorem row_subtract {f g : Fn} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hf : AnalyticOnNhd ℂ f (strip r)) (hg : AnalyticOnNhd ℂ g (strip r))
    (h1 : rowBound 2 f r b) (h2 : rowBound 2 g r u) :
    rowBound 2 (f-g) r (2*(b+u)) := by
  have hneg : rowBound 2 (-g) r u := by
    intro v hv
    simpa only [rowPower, Pi.neg_apply, norm_neg] using h2 v hv
  rw [sub_eq_add_neg]
  exact Testing.row_sum (f := f) (g := -g) hb hu
    hf.continuousOn hg.continuousOn.neg h1 hneg

end Joint

end TwistBand
