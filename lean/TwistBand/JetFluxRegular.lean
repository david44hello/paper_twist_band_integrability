-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.UniformEdges
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}
theorem flux_trace {a : ℝ} (gen : Generating F U Ω L)
    (h : ∀ x : ℝ, AnalyticAt ℂ (Function.uncurry W) (x,a))
    (hp : ∀ x : ℝ, (W x a,W (x+a:ℝ) a) ∈ Ω)
    (h0 : ∀ x : ℝ, W (x+period:ℝ) a = W x a + period)
    (h1 : Function.Periodic (fun x : ℝ => Joint.slope W x a) period)
    (h2 : Function.Periodic (fun x : ℝ => velocity W x a) period) :
    Continuous (fun x : ℝ => J L W x a) ∧ Function.Periodic (fun x : ℝ => J L W x a) period := by
  have hL : edgeReg Ω L :=
    ⟨gen.holomorphic, fun p hp' => (gen.periodic p hp').2.2⟩
  have hm : edgeReg Ω (fun p => L₁₂ L p.1 p.2) :=
    edge_reg_second gen (edge_reg_first gen hL)
  have hline : Continuous (fun y : ℝ => ((y : ℂ), (a : ℂ))) :=
    Complex.continuous_ofReal.prodMk continuous_const
  have hw : Continuous (fun y : ℝ => W y a) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (h y).continuousAt.tendsto.comp (hline.tendsto y)
  have hd : Continuous (fun y : ℝ =>
      fderiv ℂ (Function.uncurry W) ((y : ℂ), (a : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (h y).fderiv.continuousAt.tendsto.comp (hline.tendsto y)
  have hs_eq (y : ℝ) :
      Joint.slope W y a =
        fderiv ℂ (Function.uncurry W) ((y : ℂ), (a : ℂ)) (1, 0) :=
    (Phase.partials_at (h y).differentiableAt).1
  have hv_eq (y : ℝ) :
      velocity W y a =
        fderiv ℂ (Function.uncurry W) ((y : ℂ), (a : ℂ)) (0, 1) :=
    (Phase.partials_at (h y).differentiableAt).2
  have hs : Continuous (fun y : ℝ => Joint.slope W y a) := by
    simp only [hs_eq]
    exact hd.clm_apply continuous_const
  have hv : Continuous (fun y : ℝ => velocity W y a) := by
    simp only [hv_eq]
    exact hd.clm_apply continuous_const
  have ht : Continuous (fun y : ℝ => y + a) :=
    continuous_id.add continuous_const
  have hpair : Continuous (fun y : ℝ => (W y a, W (y+a:ℝ) a)) :=
    hw.prodMk (hw.comp ht)
  have hc : Continuous (fun y : ℝ => L₁₂ L (W y a) (W (y+a:ℝ) a)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (hm.1 _ (hp y)).continuousAt.tendsto.comp (hpair.tendsto y)
  unfold J
  simp only [← Complex.ofReal_add]
  constructor
  · exact hc.mul
      ((hs.mul ((hv.comp ht).add (hs.comp ht))).sub
        (hv.mul (hs.comp ht)))
  · intro y
    have hshift : y + period + a = y + a + period :=
      add_right_comm y period a
    have hper :
        L₁₂ L (W y a + period) (W (y+a:ℝ) a + period) =
          L₁₂ L (W y a) (W (y+a:ℝ) a) :=
      hm.2 _ (hp y)
    change ∀ z : ℝ, Joint.slope W (z+period:ℝ) a =
      Joint.slope W z a at h1
    change ∀ z : ℝ, velocity W (z+period:ℝ) a =
      velocity W z a at h2
    simp only [hshift, h0, h1, h2, hper]

end Jet

end TwistBand
