-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FirstOrder
public import TwistBand.Bootstrap
public import TwistBand.Riccati
public import TwistBand.IntegrateSecants
public import TwistBand.FrameAdvance
public import TwistBand.ChordSlope
public import TwistBand.EulerCurvature
public import TwistBand.Density
public import TwistBand.SobolevL2

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Motion Energy

/-- The opposing signs of the tangential displacements give an energy estimate
for the two normalized chords, uniform in the displacement. -/
theorem curvature_of_motion {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (hg : InvariantGraph F γ) (hv : BaseConjugacy (successor F γ) α V)
    (hC : ContDiff ℝ 1 γ) (hp : PositiveSpeed V)
    (hb : boundedSecants γ V (twistB F γ V α)) (hq : quadratic F γ V α) :
    curvature γ V := by
  have ha := frame_advance hg hv hp
  have h₁ := first_order_of_quadratic hq hb ha
  have h₂ := gain_of_first_order hb h₁
  have h₃ := quadratic_to_riccati hq hb ha h₂
  exact chord_energy hb h₃ hp hC hv.1 hg.2.1

/-- Pair the chord with the reversed chord based at its opposite end. This
controls the difference quotient of the slope in the rotation coordinate. -/
theorem derivative_energies {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hcurv : curvature γ V) :
    bounded (deriv γ ∘ V) ∧ bounded (deriv (successor F γ) ∘ V) := by
  have hc := graph_C1 tw hu hg hv
  have he := energy_of_chords hc hg.2.1 hv.1 hv.2.1 hcurv
  obtain ⟨hf, hLip⟩ := slope_chain_estimate (V := V) hc tw hu
  exact ⟨he, successor_energy_of_slope hc hf hg.2.1 hv.1 hv.2.1 he hLip⟩

end TwistBand
