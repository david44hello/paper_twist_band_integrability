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
theorem phase_remnant (L : ComplexPlane → ℂ) (V A R w : Trial) (t : ℂ)
    (h : let p := phaseAt L V A R w t
         EqOn (Phase.euler p.L p.t p.W)
           (Phase.nabla p.t (p.A + p.a * p.D + p.X) + p.R + p.Y) (strip r)) :
    EqOn (phaseAt L V A R w t).Y (sectionAt (remnant L V A R w) t) (strip r) := by
  let p := phaseAt L V A R w t
  have hflux : p.A + p.a * p.D + p.X =
      sectionAt (transport L V A w) t := by
    refine p.flux_eq.trans ?_
    unfold Phase.Step.J
    rewrite [p.D_same (show p.b = p.t from rfl)]
    rfl
  intro y hy
  have he : Phase.euler p.L p.t p.W y =
      Phase.nabla p.t (p.A + p.a * p.D + p.X) y + p.R y + p.Y y := h hy
  rw [hflux] at he
  change p.Y y = Phase.euler p.L p.t p.W y -
    Phase.nabla p.t (sectionAt (transport L V A w) t) y - p.R y
  rw [he]
  ring

end Joint

end TwistBand
