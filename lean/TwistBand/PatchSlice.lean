-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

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
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}
theorem raw_slice (h : Raw α r d V) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt V t) (strip r) := by
  intro y hy
  let ι : ℂ → ComplexPlane := fun z => (z, t)
  have hi : AnalyticAt ℂ ι y := by
    change AnalyticAt ℂ (fun z : ℂ => (z, t)) y
    first
    | exact analyticAt_id.prodMk analyticAt_const
    | exact analyticAt_id.prod analyticAt_const
    | fun_prop
  have hv : AnalyticAt ℂ (Function.uncurry V) (ι y) :=
    h.an (ι y) ⟨hy, ht⟩
  change AnalyticAt ℂ (Function.uncurry V ∘ ι) y
  exact hv.comp hi

end Joint

end TwistBand
