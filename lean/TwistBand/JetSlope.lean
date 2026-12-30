-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.FixedTaylorB
public import TwistBand.FieldSlope

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}
theorem slope_parameter (h : AnalyticAt ℂ (Function.uncurry W) (x,t)) :
    DifferentiableAt ℂ (Joint.slope W x) t := by
  have hc : DifferentiableAt ℂ
      (fun _ : ComplexPlane => ((1,0) : ComplexPlane)) (x,t) := by
    fun_prop
  have hd : DifferentiableAt ℂ
      (fun p : ComplexPlane => fderiv ℂ (Function.uncurry W) p (1,0)) (x,t) :=
    h.fderiv.differentiableAt.clm_apply hc
  have ha : ∀ᶠ p in 𝓝 (x,t), AnalyticAt ℂ (Function.uncurry W) p := by
    first
    | exact h.eventually_analyticAt
    | have ho : IsOpen {p : ComplexPlane | AnalyticAt ℂ (Function.uncurry W) p} := by
        apply isOpen_analyticAt
      exact ho.mem_nhds h
    | obtain ⟨q, r, hq⟩ := h
      filter_upwards [Metric.eball_mem_nhds (x,t) hq.r_pos] with p hp
      exact hq.analyticAt hp
  have hs : DifferentiableAt ℂ (Function.uncurry (Joint.slope W)) (x,t) := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ha] with p hp
    rcases p with ⟨y,u⟩
    have he := (Phase.partials_at hp.differentiableAt).1
    first
    | exact he
    | exact he.symm
  have hi : DifferentiableAt ℂ (fun z : ℂ => (x,z)) t := by
    fun_prop
  exact hs.comp t hi

end Jet

end TwistBand
