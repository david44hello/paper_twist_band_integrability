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
theorem phase_excess (L : ComplexPlane → ℂ) (V A R w : Trial) (t : ℂ) :
    (phaseAt L V A R w t).X = sectionAt (excess L V A w) t ∧
    (phaseAt L V A R w t).A + (phaseAt L V A R w t).a * (phaseAt L V A R w t).D =
      sectionAt (fluxAt L V A w) t := by
  unfold Phase.Step.X Phase.Step.J
  rewrite [(phaseAt L V A R w t).D_same rfl]
  exact ⟨rfl, rfl⟩

end Joint

end TwistBand
