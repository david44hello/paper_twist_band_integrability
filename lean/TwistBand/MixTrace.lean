-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.ProjectSlice
public import TwistBand.StripInversionData
public import TwistBand.JetLift
public import TwistBand.FieldDifference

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
theorem slice_shape (h : Shape α r d A) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt A t) (strip r) := by
  intro y hy
  let i : ℂ → ComplexPlane := fun z => (z,t)
  have hi : Differentiable ℂ i := by
    unfold i
    fun_prop
  have hai : AnalyticAt ℂ i y := by
    apply hi.analyticAt
  have ha : AnalyticAt ℂ (Function.uncurry A) (i y) :=
    h.analytic (y,t) ⟨hy, ht⟩
  change AnalyticAt ℂ ((Function.uncurry A) ∘ i) y
  exact ha.comp hai

end Joint

end TwistBand
