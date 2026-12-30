-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Curvature
public import TwistBand.SobolevAC
public import TwistBand.SobolevTransport
public import TwistBand.FrameShear
public import TwistBand.FrameRemainder
public import TwistBand.CompactFrames
public import TwistBand.SecantSize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Energy Motion

theorem sobolev_of_energy {g V : ℝ → ℝ} (hc : ContDiff ℝ 1 g)
    (hp : Function.Periodic (deriv g) period)
    (hl : Lift V) (hb : BoundedSlopes V) (hs : PositiveSpeed V)
    (he : bounded (deriv g ∘ V)) : W22 g := by
  have hd := (contDiff_one_iff_deriv.mp hc).2
  have hcomp := hd.comp hs.1.continuous
  have ha := quotient_ac hcomp he
  have h2 := memLp_deriv_of_energy hcomp he ha
  exact ⟨hc, transfer_w12 hd hp hl hb hs ha h2⟩

theorem regular_of_quadratic {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hs : PositiveSpeed V)
    (hq : quadratic F γ V α) : Regular F γ V := by
  have hc := graph_C1 tw hu hg hv
  have hf := graph_successor_C1 tw hu hg hv
  have hfper := (increasing_successor tw hu hg).2.1
  have hp : Function.Periodic (deriv γ) period := by
    intro x
    have heq : (fun z => γ (z+period)) =ᶠ[𝓝 x] γ := Eventually.of_forall hg.2.1
    simpa only [deriv_comp_add_const] using heq.deriv_eq
  have hb := bounded_secants tw hu hg hv hs hc (graph_lipschitz tw hu hg hv)
  have hcurv := curvature_of_motion hg hv hc hs hb hq
  obtain ⟨e1,e2⟩ := derivative_energies tw hu hg hv hcurv
  exact ⟨sobolev_of_energy hc hp hv.1 hv.2.1 hs e1,
    sobolev_of_energy hf.1 (lift_deriv_periodic hfper) hv.1 hv.2.1 hs e2,hs⟩

theorem compact_quadratic_of_taylor {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) (hs : PositiveSpeed V)
    (ht : uniformTaylor F U (point γ V '' Icc 0 period)) :
    compactQuad F U γ V α := by
  have hc := graph_C1 tw hu hg hv
  exact moving_taylor (linear_shear tw hu hg hv hs hc)
    (frame_bounds hs hc hv.1 hg.2.1) ht

end TwistBand
