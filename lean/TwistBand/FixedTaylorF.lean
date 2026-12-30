-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.EdgeLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed

private lemma analyticAt_first_partial
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane} {a b : ℂ}
    (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ L Ω)
    (hab : (a,b) ∈ Ω) :
    AnalyticAt ℂ (L₁ L a) b := by
  let S := (fun t : ℂ => (a,t)) ⁻¹' Ω
  have hs : IsOpen S :=
    ho.preimage (by fun_prop : Continuous (fun t : ℂ => (a,t)))
  have hd : DifferentiableOn ℂ
      (fun t : ℂ => fderiv ℂ L (a,t) (1,0)) S := by
    intro t ht
    have hi : DifferentiableAt ℂ (fun u : ℂ => (a,u)) t := by
      fun_prop
    have hD : DifferentiableAt ℂ
        (fun u : ℂ => fderiv ℂ L (a,u)) t :=
      (ha (a,t) ht).fderiv.differentiableAt.comp t hi
    have hc : DifferentiableAt ℂ
        (fun _ : ℂ => ((1,0) : ComplexPlane)) t := by
      fun_prop
    exact (hD.clm_apply hc).differentiableWithinAt
  have hl : DifferentiableOn ℂ (L₁ L a) S := by
    apply hd.congr
    intro t ht
    exact (Phase.partials_at (ha (a,t) ht).differentiableAt).1
  exact hl.analyticAt (hs.mem_nhds (show b ∈ S from hab))

theorem phase_taylor_forward {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn} {F : Plane → Plane} {U : Set Plane}
    (hg : Generating F U Ω L)
    (h : Prepared L Ω α r s η M k e V A R w)
    (taylor : ∀ {f : ℂ → ℂ} {z w : ℂ} {d M : ℝ}, 0 < d →
      AnalyticOnNhd ℂ f (Metric.closedBall z (2*d)) →
      (∀ x ∈ Metric.closedBall z (2*d), ‖deriv f x‖ ≤ M) →
      ‖w‖ ≤ d → ‖f (z+w) - f z - deriv f z * w‖ ≤ M/d * ‖w‖^2) :
    let p := make L α V A R w
    ∀ y ∈ strip (r+η*s), ‖p.forwardRem y‖ ≤ (M^3/(η*s))*‖p.D y‖^2 := by
  intro p y hy
  let d := η*s
  have hd : 0 < d := mul_pos h.hη h.hs
  have hM : 0 ≤ M := le_trans zero_le_one h.hM
  have hsize : k*s*e ≤ d/8 := by
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_right h.small h.hs.le]
  have hy' : |y.im| ≤ r+d := hy
  have hw : ∀ x ∈ strip (r+d), ‖w x‖ ≤ d/8 := by
    intro x hx
    have hx' : x ∈ strip (r+2*(η*s)) := by
      change |x.im| ≤ r+d at hx
      change |x.im| ≤ r+2*d
      linarith only [hx, hd]
    exact (h.hw.size x hx').trans hsize
  have hya : y + (α : ℂ) ∈ strip (r+d) := by
    change |(y + (α : ℂ)).im| ≤ r+d
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hy'
  have hD : ‖p.D y‖ ≤ d := by
    rw [p.D_same (by rfl)]
    change ‖w (y + (α : ℂ)) - w y‖ ≤ d
    refine (norm_sub_le _ _).trans ?_
    linarith only [hw _ hya, hw y hy, hd]
  have hgy : |(p.g y).im| ≤ r+2*d := by
    change |(y + w y).im| ≤ r+2*d
    rw [Complex.add_im]
    refine (abs_add_le _ _).trans ?_
    linarith only [hy', Complex.abs_im_le_norm (w y), hw y hy, hd]
  have hcenter : p.g y ∈ strip (r+4*(η*s)) := by
    change |(p.g y).im| ≤ r+4*d
    linarith only [hgy, hd]
  let z := p.g y + (α : ℂ)
  let f := fun x : ℂ => L₁ L (V (p.g y)) (V x)
  have hz : |z.im| ≤ r+2*d := by
    simpa only [z, Complex.add_im, Complex.ofReal_im, add_zero] using hgy
  have hlocal : ∀ x ∈ Metric.closedBall z (2*d),
      AnalyticAt ℂ f x ∧
      deriv f x = deriv V x * L₁₂ L (V (p.g y)) (V x) ∧
      ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    have hxz : ‖x-z‖ ≤ 2*d := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hx' : x ∈ strip (r+4*(η*s)) := by
      change |x.im| ≤ r+4*d
      have hdiff := Complex.abs_im_le_norm (x-z)
      rw [Complex.sub_im] at hdiff
      calc
        |x.im| = |x.im - z.im + z.im| := by rw [sub_add_cancel]
        _ ≤ |x.im - z.im| + |z.im| := abs_add_le _ _
        _ ≤ r+4*d := by linarith only [hdiff, hxz, hz]
    have hdist : ‖x-z‖ ≤ M⁻¹ := by
      have hm : 4*d ≤ M⁻¹ := h.margin
      linarith only [hxz, hd, hm]
    obtain ⟨hp, hm⟩ := h.hb.neighbor (p.g y) hcenter x hx' hdist
    have ha := analyticAt_first_partial hg.op hg.holomorphic hp
    have hv := h.hp.lift.an x hx'
    have heq : deriv f x = deriv V x * L₁₂ L (V (p.g y)) (V x) := by
      have hh := ha.differentiableAt.hasDerivAt.comp x
        hv.differentiableAt.hasDerivAt
      rw [mul_comm]
      exact hh.deriv
    refine ⟨ha.comp hv, heq, ?_⟩
    rw [heq, norm_mul, sq]
    exact mul_le_mul (h.hb.speed x hx').2.1 hm (norm_nonneg _) hM
  have ht := taylor (f := f) (z := z) (w := p.D y) (d := d) (M := M^2)
    hd (fun x hx => (hlocal x hx).1)
    (fun x hx => (hlocal x hx).2.2) hD
  have hzmem : z ∈ Metric.closedBall z (2*d) :=
    Metric.mem_closedBall_self (by positivity)
  rw [(hlocal z hzmem).2.1] at ht
  change ‖deriv V (p.g y) *
    (f (z + p.D y) - f z -
      deriv V z * L₁₂ L (V (p.g y)) (V z) * p.D y)‖ ≤
    (M^3/d)*‖p.D y‖^2
  rw [norm_mul]
  calc
    _ ≤ M * (M^2/d * ‖p.D y‖^2) :=
      mul_le_mul (h.hb.speed _ hcenter).2.1 ht (norm_nonneg _) hM
    _ = (M^3/d)*‖p.D y‖^2 := by ring

end TwistBand
