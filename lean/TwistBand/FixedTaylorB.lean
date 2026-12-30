-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.EdgeLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed

lemma backward_mixed_derivative
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {F : Plane → Plane} {U : Set Plane}
    (hg : Generating F U Ω L) {a b : ℂ} (hab : (a,b) ∈ Ω) :
    HasDerivAt (fun u => L₂ L u b) (L₁₂ L a b) a := by
  let z : ComplexPlane := (a,b)
  have hz : z ∈ Ω := hab
  have hc : ContDiffAt ℂ ⊤ L z := (hg.holomorphic z hz).contDiffAt
  have hd : DifferentiableAt ℂ (fderiv ℂ L) z :=
    (hg.holomorphic z hz).fderiv.differentiableAt
  let H := fderiv ℂ (fderiv ℂ L) z
  let D : ComplexPlane → (ComplexPlane →L[ℂ] ℂ) :=
    fun v => (ContinuousLinearMap.apply ℂ ℂ v).comp H
  have hev (v : ComplexPlane) (g : ComplexPlane → ℂ)
      (he : ∀ w, DifferentiableAt ℂ L w → g w = fderiv ℂ L w v) :
      HasFDerivAt g (D v) z := by
    have hcomp : HasFDerivAt (fun w => fderiv ℂ L w v) (D v) z :=
      (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hg.op.mem_nhds hz] with w hw
    exact he w (hg.holomorphic w hw).differentiableAt
  have h₁ : HasFDerivAt (fun w : ComplexPlane => L₁ L w.1 w.2)
      (D (1,0)) z := by
    apply hev
    intro w hw
    exact (Phase.partials_at (x := w.1) (z := w.2) hw).1
  have h₂ : HasFDerivAt (fun w : ComplexPlane => L₂ L w.1 w.2)
      (D (0,1)) z := by
    apply hev
    intro w hw
    exact (Phase.partials_at (x := w.1) (z := w.2) hw).2
  have ha : HasDerivAt (fun u : ℂ => (u,b)) (1,0) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  have hb : HasDerivAt (fun u : ℂ => (a,u)) (0,1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have hy := h₁.comp_hasDerivAt b hb
  have hx := h₂.comp_hasDerivAt a ha
  have h₁₂ : D (0,1) (1,0) = L₁₂ L a b := by
    calc
      D (0,1) (1,0) = D (1,0) (0,1) := by
        exact hc.isSymmSndFDerivAt le_top (1,0) (0,1)
      _ = L₁₂ L a b := hy.deriv.symm
  rw [← h₁₂]
  exact hx

private lemma backward_derivative_on_ball
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn} {F : Plane → Plane} {U : Set Plane}
    (hg : Generating F U Ω L)
    (h : Prepared L Ω α r s η M k e V A R w)
    {c x : ℂ} (hc : c ∈ strip (r+3*(η*s)/2))
    (hx : x ∈ Metric.ball (c - (α : ℂ)) (5*(η*s)/2)) :
    HasDerivAt (fun u => L₂ L (V u) (V c))
      (deriv V x * L₁₂ L (V x) (V c)) x ∧
    ‖deriv V x * L₁₂ L (V x) (V c)‖ ≤ M^2 := by
  have hd : 0 < η*s := mul_pos h.hη h.hs
  change |c.im| ≤ r+3*(η*s)/2 at hc
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hc' : c ∈ strip (r+4*(η*s)) := by
    change |c.im| ≤ r+4*(η*s)
    linarith only [hc, hd]
  have hx' : x ∈ strip (r+4*(η*s)) := by
    change |x.im| ≤ r+4*(η*s)
    have hi := Complex.abs_im_le_norm (x - (c - (α : ℂ)))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    have hi' := abs_le.mp hi
    have hc'' := abs_le.mp hc
    apply abs_le.mpr
    constructor
    · linarith only [hi'.1, hc''.1, hx]
    · linarith only [hi'.2, hc''.2, hx]
  have hnear : ‖c - (x + (α : ℂ))‖ ≤ M⁻¹ := by
    rw [show c - (x + (α : ℂ)) = -(x - (c - (α : ℂ))) by ring, norm_neg]
    linarith only [hx, hd, h.margin]
  obtain ⟨hin, hmix⟩ := h.hb.neighbor x hx' c hc' hnear
  have hv := (h.hp.lift.an x hx').differentiableAt.hasDerivAt
  constructor
  · simpa only [Function.comp_def, mul_comm] using
      (backward_mixed_derivative hg hin).comp x hv
  · rw [norm_mul, pow_two]
    exact mul_le_mul (h.hb.speed x hx').2.1 hmix
      (norm_nonneg _) (zero_le_one.trans h.hM)

theorem phase_taylor_backward {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn} {F : Plane → Plane} {U : Set Plane}
    (hg : Generating F U Ω L)
    (h : Prepared L Ω α r s η M k e V A R w)
    (taylor : ∀ {f : ℂ → ℂ} {z w : ℂ} {d M : ℝ}, 0 < d →
      AnalyticOnNhd ℂ f (Metric.closedBall z (2*d)) →
      (∀ x ∈ Metric.closedBall z (2*d), ‖deriv f x‖ ≤ M) →
      ‖w‖ ≤ d → ‖f (z+w) - f z - deriv f z * w‖ ≤ M/d * ‖w‖^2) :
    let p := make L α V A R w
    ∀ y ∈ strip (r+η*s), ‖p.backwardRem y‖ ≤ (M^3/(η*s))*‖Phase.back p.t p.D y‖^2 := by
  intro p y hy
  let d := η*s
  have hd : 0 < d := mul_pos h.hη h.hs
  have hy₀ : |y.im| ≤ r+d := hy
  have hw : ∀ t ∈ strip (r+d), ‖w t‖ ≤ d/8 := by
    intro t ht
    have ht' : t ∈ strip (r+2*(η*s)) := by
      change |t.im| ≤ r+d at ht
      change |t.im| ≤ r+2*d
      linarith only [ht, hd]
    refine (h.hw.size t ht').trans ?_
    dsimp [d]
    linarith only [mul_le_mul_of_nonneg_right h.small h.hs.le]
  have hym : y - (α : ℂ) ∈ strip (r+d) := by
    change |(y - (α : ℂ)).im| ≤ r+d
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hy₀
  let c := p.g y
  let z := c - (α : ℂ)
  let u := p.D (y - p.t)
  have hc : c ∈ strip (r+3*(η*s)/2) := by
    change |(y + w y).im| ≤ r+3*d/2
    rw [Complex.add_im]
    refine (abs_add_le _ _).trans ?_
    have hi := (Complex.abs_im_le_norm (w y)).trans (hw y hy)
    linarith only [hy₀, hi, hd]
  have hc' : c ∈ strip (r+4*(η*s)) := by
    change |c.im| ≤ r+3*d/2 at hc
    change |c.im| ≤ r+4*d
    linarith only [hc, hd]
  have hu : ‖u‖ ≤ d := by
    change ‖p.D (y - p.t)‖ ≤ d
    rw [p.D_same (by rfl)]
    change ‖w (y - (α : ℂ) + (α : ℂ)) - w (y - (α : ℂ))‖ ≤ d
    rw [sub_add_cancel]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hw y hy, hw _ hym, hd]
  let f : Fn := fun x => L₂ L (V x) (V c)
  let m : Fn := fun x => deriv V x * L₁₂ L (V x) (V c)
  have hder : ∀ x ∈ Metric.ball z (5*d/2),
      HasDerivAt f (m x) x ∧ ‖m x‖ ≤ M^2 := by
    intro x hx
    exact backward_derivative_on_ball hg h hc hx
  have hsub : Metric.closedBall z (2*d) ⊆ Metric.ball z (5*d/2) := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith only [hx, hd]
  have hf : DifferentiableOn ℂ f (Metric.ball z (5*d/2)) := by
    intro x hx
    exact (hder x hx).1.differentiableAt.differentiableWithinAt
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall z (2*d)) := by
    intro x hx
    exact hf.analyticOnNhd Metric.isOpen_ball x (hsub hx)
  have hbound : ∀ x ∈ Metric.closedBall z (2*d), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    obtain ⟨hfx, hmx⟩ := hder x (hsub hx)
    rw [hfx.deriv]
    exact hmx
  have hz : z ∈ Metric.ball z (5*d/2) :=
    Metric.mem_ball_self (by positivity)
  have hneg : ‖-u‖ ≤ d := by
    rw [norm_neg]
    exact hu
  have ht := taylor (f := f) (z := z) (w := -u) (d := d) (M := M^2)
    hd ha hbound hneg
  rw [norm_neg, (hder z hz).1.deriv, ← sub_eq_add_neg, mul_neg,
    sub_neg_eq_add] at ht
  change ‖deriv V c * (f (z-u) - f z + m z * u)‖ ≤ M^3/d * ‖u‖^2
  rw [norm_mul]
  calc
    _ ≤ M * (M^2/d * ‖u‖^2) :=
      mul_le_mul (h.hb.speed c hc').2.1 ht
        (norm_nonneg _) (zero_le_one.trans h.hM)
    _ = _ := by ring

end TwistBand
