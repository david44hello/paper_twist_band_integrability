-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltPerturb
public import TwistBand.TiltNeighbors
public import TwistBand.TiltPointwise
public import TwistBand.TiltLipschitz
public import TwistBand.TiltLinear
public import TwistBand.TiltAlgebra
public import TwistBand.TiltForwardRem
public import TwistBand.TiltBackwardRem

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected
variable {α r r' d δ a b M e x : ℝ} {H W V B : Trial} {t y : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ}

private theorem difference_values (W : Trial) (y t : ℂ) :
    diff W (y+t/2) t = increment W y t ∧
    diff W (y-t/2) t = increment W (y-t) t := by
  unfold diff increment Phase.delta sectionAt
  rw [show y+t/2+t/2 = y+t by ring, add_sub_cancel_right,
    sub_add_cancel,show y-t/2-t/2 = y-t by ring,sub_add_cancel]
  exact ⟨rfl,rfl⟩

private theorem phase_control (h : Update L V W H B α r d δ M e x a b)
    (hd : 0 < δ) (hx : x ≤ δ/2) (hy : (y,t) ∈ box α r d 1) :
    DifferentiableAt ℂ (sectionAt W t) y ∧ ‖deriv (trialStep L V W t).g y‖ ≤ 2 ∧
    ‖W y t‖ ≤ x ∧ ‖increment W y t‖ ≤ 2*x ∧ ‖increment W (y-t) t‖ ≤ 2*x := by
  obtain ⟨_,_,hz,hp,hm⟩ := half_neighbors hy
  have hb {z : ℂ} (hw : (z,t) ∈ box α r d 0) : ‖W z t‖ ≤ x :=
    h.change (z,t) ⟨hw.1.trans (by linarith),hw.2⟩
  have hzy : y ∈ strip r := by simpa only [box,mem_setOf_eq,zero_mul,add_zero,strip] using hz.1
  have hh : AnalyticOnNhd ℂ (sectionAt W t) (strip (r+δ)) :=
    slice_analytic (h.phase.shrink (by linarith) le_rfl) hy.2
  have hw := (hh y (le_trans hzy (by linarith : r ≤ r+δ))).differentiableAt
  have hs : supBound (sectionAt W t) (r+δ) x := by
    intro z hz
    apply h.change (z,t)
    refine ⟨?_,hy.2⟩
    simpa only [zero_mul, add_zero] using (le_trans hz (by linarith : r+δ ≤ r+2*δ))
  have hder := (phase_cauchy hd hh hs y hzy).trans ((div_le_one hd).mpr (by linarith))
  have hdiff := (norm_sub_le (W (y+t) t) (W y t)).trans (add_le_add (hb hp) (hb hz))
  refine ⟨hw,?_,hb hz,by simpa [increment,Phase.delta,sectionAt,two_mul] using hdiff,?_⟩
  · rw [((trialStep L V W t).g_hasDerivAt y hw).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    exact (add_le_add le_rfl hder).trans (by norm_num)
  · simpa [increment,Phase.delta,sectionAt,two_mul] using
      (norm_sub_le (W y t) (W (y-t) t)).trans (add_le_add (hb hz) (hb hm))

/-- A phase composition on the rectangular domain suffices because
the Euler equation is estimated only where both neighbors remain inside. -/
theorem change_estimate (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r' d δ M) (hr : r+4*δ ≤ r')
    (hd : 0 < δ) (hδ : δ ≤ 1) (hx : 0 ≤ x) (hxδ : x ≤ δ/2)
    (he : 0 ≤ e) (hb : 0 ≤ b) (h : Update L V W H B α r d δ M e x a b) :
    Shape α r d (reparam V W) ∧ change α r d (2*M/δ*x) V (reparam V W) ∧
    Joint.small L α r d (defectCost M δ e x a b) (reparam V W) := by
  obtain ⟨hs,hc⟩ := lift_motion p hr hd hδ hx hxδ h.phase h.change
  refine ⟨hs,hc,?_⟩
  rintro ⟨y,t⟩ hyt hsum
  have hy : (y,t) ∈ box α r d 1 := ⟨by simpa using hsum,hyt.2⟩
  obtain ⟨hp,hm,_⟩ := half_neighbors hy
  obtain ⟨hw,hder,h0,h1,h2⟩ := phase_control h hd hxδ hy
  have hdw := h0.trans (by linarith : x ≤ δ)
  have h2x : 2*x ≤ δ := by linarith
  have hV : DifferentiableAt ℂ (sectionAt V t) (y+W y t) := by
    apply (slice_shape p.lift (show ‖t-(α:ℂ)‖ ≤ d from hyt.2) _ _).differentiableAt
    change |(y+W y t).im| ≤ r'
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans ((add_le_add hyt.1
      ((Complex.abs_im_le_norm _).trans hdw)).trans (by linarith))
  have hM0 := zero_le_one.trans p.size
  have hpert {z : ℂ} (hz : (z,t) ∈ box α r d (1/2)) :
      ‖skew L V (z+W y t) t - skew L V z t‖ ≤ M/δ*x :=
    (variation_on_strip h.coef h.size hd hz hdw).trans
      (mul_le_mul_of_nonneg_left h0 (by positivity))
  have hrp := forward_remainder gen p hd hr hy hdw (h1.trans h2x)
  have hrm := backward_remainder gen p hd hr hy hdw (h2.trans h2x)
  have hid := taylor_formula (L:=L) (V:=V) (W:=W) hV hw
  change ‖Jet.E L (reparam V W) y t‖ ≤ _
  rw [hid]
  rw [add_right_comm y (W y t) (t/2),show y+W y t-t/2 = y-t/2+W y t by ring]
  obtain ⟨hplus,hminus⟩ := difference_values W y t
  refine defect_bound p.size hd hx he hb hder (linear_bound h hd p.size hb hy hp hm)
    ((variation_on_strip h.err h.small hd hy hdw).trans (mul_le_mul_of_nonneg_left h0 (by positivity)))
    (hpert hp) (hpert hm) ?_ ?_ ?_ ?_
  · rwa [hplus]
  · rwa [hminus]
  · rwa [hplus]
  · rwa [hminus]

end Tilt

end TwistBand
