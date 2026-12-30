-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.FixedTaylorF
public import TwistBand.FixedTaylorB
public import TwistBand.CauchyRemainder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma start_directional_deriv
    {P : ℂ → ComplexPlane} {u : ComplexPlane} {c : ℂ}
    (hp : HasDerivAt P u c)
    (hd : DifferentiableAt ℂ (fderiv ℂ L) (P c))
    (w : ComplexPlane) :
    HasDerivAt (fun x => fderiv ℂ L (P x) w)
      (fderiv ℂ (fderiv ℂ L) (P c) u w) c := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ w
  exact ev.hasFDerivAt.comp_hasDerivAt c
    (hd.hasFDerivAt.comp_hasDerivAt c hp)

private lemma start_backward_mixed
    (hg : Generating F U Ω L) {a b : ℂ} (hab : (a,b) ∈ Ω) :
    HasDerivAt (fun u => L₂ L u b) (L₁₂ L a b) a := by
  have ha := hg.holomorphic (a,b) hab
  have hc : ContDiffAt ℂ (minSmoothness ℂ 2) L (a,b) := ha.contDiffAt
  have hd : DifferentiableAt ℂ (fderiv ℂ L) (a,b) :=
    ha.fderiv.differentiableAt
  have hs : fderiv ℂ (fderiv ℂ L) (a,b) (0,1) (1,0) =
      fderiv ℂ (fderiv ℂ L) (a,b) (1,0) (0,1) :=
    hc.isSymmSndFDerivAt le_rfl (0,1) (1,0)
  have h₁ : HasDerivAt (L₁ L a)
      (fderiv ℂ (fderiv ℂ L) (a,b) (0,1) (1,0)) b := by
    have hp : HasDerivAt (fun u : ℂ => (a,u)) ((0,1) : ComplexPlane) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    have heq : L₁ L a =ᶠ[𝓝 b] fun u => fderiv ℂ L (a,u) (1,0) := by
      have hmem : ∀ᶠ u : ℂ in 𝓝 b, (a,u) ∈ Ω :=
        hp.continuousAt (hg.op.mem_nhds hab)
      filter_upwards [hmem] with u hu
      exact (Phase.partials_at (hg.holomorphic (a,u) hu).differentiableAt).1
    exact (start_directional_deriv (L := L) hp hd (1,0)).congr_of_eventuallyEq heq
  have h₂ : HasDerivAt (fun u => L₂ L u b)
      (fderiv ℂ (fderiv ℂ L) (a,b) (1,0) (0,1)) a := by
    have hp : HasDerivAt (fun u : ℂ => (u,b)) ((1,0) : ComplexPlane) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    have heq : (fun u => L₂ L u b) =ᶠ[𝓝 a]
        fun u => fderiv ℂ L (u,b) (0,1) := by
      have hmem : ∀ᶠ u : ℂ in 𝓝 a, (u,b) ∈ Ω :=
        hp.continuousAt (hg.op.mem_nhds hab)
      filter_upwards [hmem] with u hu
      exact (Phase.partials_at (hg.holomorphic (u,b) hu).differentiableAt).2
    exact (start_directional_deriv (L := L) hp hd (0,1)).congr_of_eventuallyEq heq
  unfold L₁₂
  rw [h₁.deriv, hs]
  exact h₂

private lemma start_strip_of_norm_sub
    {x z : ℂ} {r d s : ℝ}
    (hz : z ∈ strip r) (hx : ‖x - z‖ ≤ d) (hrs : r + d ≤ s) :
    x ∈ strip s := by
  change |z.im| ≤ r at hz
  change |x.im| ≤ s
  have hi := (Complex.abs_im_le_norm (x - z)).trans hx
  rw [Complex.sub_im] at hi
  calc
    |x.im| = |z.im + (x.im - z.im)| := by
      rw [show z.im + (x.im - z.im) = x.im by ring]
    _ ≤ |z.im| + |x.im - z.im| := abs_add_le _ _
    _ ≤ r + d := add_le_add hz hi
    _ ≤ s := hrs

private lemma start_backward_derivative_on_ball
    (hg : Generating F U Ω L)
    (h : Prepared L Ω V A R Z α M B S e)
    {c x : ℂ} (hc : c ∈ strip S)
    (hz : c - (α : ℂ) ∈ strip (S/2))
    (hx : x ∈ Metric.ball (c - (α : ℂ)) (S/2)) :
    HasDerivAt (fun u => L₂ L (V u) (V c))
      (deriv V x * L₁₂ L (V x) (V c)) x ∧
    ‖deriv V x * L₁₂ L (V x) (V c)‖ ≤ M^2 := by
  have hdist : ‖x - (c - (α : ℂ))‖ ≤ S/2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hx.le
  have hxS : x ∈ strip S :=
    start_strip_of_norm_sub hz hdist (by linarith)
  have hnear : ‖c - (x + (α : ℂ))‖ ≤ M⁻¹ := by
    rw [show c - (x + (α : ℂ)) = -(x - (c - (α : ℂ))) by ring,
      norm_neg]
    exact hdist.trans (by linarith [h.hs, h.margin])
  obtain ⟨hΩ, hL⟩ := h.bounds.neighbor x hxS c hc hnear
  constructor
  · have hV := (h.lift.lift.an x hxS).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using
      (start_backward_mixed hg hΩ).comp x hV
  · rw [norm_mul, sq]
    exact mul_le_mul (h.bounds.speed x hxS).2.1 hL
      (norm_nonneg _) (by linarith [h.hm])

private lemma start_backward_disk
    (hg : Generating F U Ω L)
    (h : Prepared L Ω V A R Z α M B S e)
    {c D : ℂ} (hc : c ∈ strip S)
    (hz : c - (α : ℂ) ∈ strip (S/2))
    (hD : ‖D‖ ≤ S/8) :
    ‖deriv V c *
      (L₂ L (V (c - (α : ℂ) - D)) (V c) -
       L₂ L (V (c - (α : ℂ))) (V c) +
       deriv V (c - (α : ℂ)) *
         L₁₂ L (V (c - (α : ℂ))) (V c) * D)‖ ≤
      (8*M^3/S)*‖D‖^2 := by
  let z := c - (α : ℂ)
  let f : Fn := fun u => L₂ L (V u) (V c)
  have hd : 0 < S/8 := by linarith [h.hs]
  have hsub : Metric.closedBall z (2*(S/8)) ⊆ Metric.ball z (S/2) := by
    intro x hx
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt (by linarith [h.hs]))
  have hdiff : DifferentiableOn ℂ f (Metric.ball z (S/2)) := by
    intro x hx
    exact (start_backward_derivative_on_ball hg h hc hz hx).1.differentiableAt.differentiableWithinAt
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall z (2*(S/8))) := by
    intro x hx
    exact hdiff.analyticOnNhd Metric.isOpen_ball x (hsub hx)
  have hb : ∀ x ∈ Metric.closedBall z (2*(S/8)), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    obtain ⟨hdx, hbx⟩ :=
      start_backward_derivative_on_ball hg h hc hz (hsub hx)
    have hfx : deriv f x = deriv V x * L₁₂ L (V x) (V c) := hdx.deriv
    rw [hfx]
    exact hbx
  have hzball : z ∈ Metric.ball z (S/2) :=
    Metric.mem_ball_self (by linarith [h.hs])
  have hfz : deriv f z = deriv V z * L₁₂ L (V z) (V c) :=
    (start_backward_derivative_on_ball hg h hc hz hzball).1.deriv
  have hw : ‖-D‖ ≤ S/8 := by
    rw [norm_neg]
    exact hD
  have hrem := disk_remainder (f := f) (z := z) (w := -D) hd ha hb hw
  rw [hfz, norm_neg, ← sub_eq_add_neg, mul_neg, sub_neg_eq_add] at hrem
  rw [norm_mul]
  calc
    _ ≤ M * (M^2 / (S/8) * ‖D‖^2) :=
      mul_le_mul (h.bounds.speed c hc).2.1 hrem
        (norm_nonneg _) (by linarith [h.hm])
    _ = (8*M^3/S)*‖D‖^2 := by
      have hS := h.hs
      field_simp <;> ring

theorem start_backward (hg : Generating F U Ω L) (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) :
    let p := step L V A R Z α t
    ∀ y ∈ strip (S/4), ‖p.backwardRem y‖ ≤ (8*M^3/S)*‖back p.t p.D y‖^2 := by
  let p := step L V A R Z α t
  change Moves p S e B at hm
  change ∀ y ∈ strip (S/4),
    ‖p.backwardRem y‖ ≤ (8*M^3/S)*‖back p.t p.D y‖^2
  intro y hy
  have hy₂ : y ∈ strip (S/2) := by
    change |y.im| ≤ S/4 at hy
    change |y.im| ≤ S/2
    linarith [h.hs]
  have hc : p.g y ∈ strip S := by
    have hg' := hm.g y hy₂
    change |(p.g y).im| ≤ 3*S/4 at hg'
    change |(p.g y).im| ≤ S
    linarith [h.hs]
  have hback := hm.back y hy
  have hyα : y - (α : ℂ) ∈ strip (S/4) := by
    change |y.im| ≤ S/4 at hy
    change |(y - (α : ℂ)).im| ≤ S/4
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hy
  have hnear : ‖(p.g y - (α : ℂ)) - (y - (α : ℂ))‖ ≤ S/16 := by
    have hh : p.g y - (α : ℂ) ∈
        Metric.closedBall (y - (α : ℂ)) (S/16) := hback.2.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hh
    exact hh
  have hz : p.g y - (α : ℂ) ∈ strip (S/2) :=
    start_strip_of_norm_sub hyα hnear (by linarith [h.hs])
  have hD : ‖p.D (y - p.t)‖ ≤ S/8 := by
    refine (hm.diff (y - p.t) hback.1).1.trans ?_
    calc
      B*S^2*e = (B*e)*S^2 := by ring
      _ ≤ (1/64)*S^2 :=
        mul_le_mul_of_nonneg_right h.fit (sq_nonneg S)
      _ ≤ S/8 := by
        nlinarith only [h.hs, mul_le_mul_of_nonneg_left h.hs1 h.hs.le]
  exact start_backward_disk hg h hc hz hD

end Origin

end TwistBand
