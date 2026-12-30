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

private lemma start_forward_partial {a b : ℂ}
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

private lemma start_forward_disk
    (hg : Generating F U Ω L) (h : Prepared L Ω V A R Z α M B S e)
    {c : ℂ} (hc : c ∈ strip (3*S/4))
    (x : ℂ) (hx : x ∈ Metric.closedBall (c + (α : ℂ)) (2*(S/8))) :
    AnalyticAt ℂ (fun u => L₁ L (V c) (V u)) x ∧
    deriv (fun u => L₁ L (V c) (V u)) x =
      deriv V x * L₁₂ L (V c) (V x) ∧
    ‖deriv (fun u => L₁ L (V c) (V u)) x‖ ≤ M^2 := by
  have hs := h.hs
  have hc' : |c.im| ≤ 3*S/4 := hc
  have hcS : c ∈ strip S := by
    change |c.im| ≤ S
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hxS : x ∈ strip S := by
    have hi := (Complex.abs_im_le_norm (x - (c + (α : ℂ)))).trans hx
    rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero] at hi
    change |x.im| ≤ S
    rw [abs_le] at hi hc' ⊢
    constructor <;> linarith
  have hnear : ‖x - (c + (α : ℂ))‖ ≤ M⁻¹ :=
    hx.trans (by linarith [h.margin])
  obtain ⟨hΩ, hmix⟩ := h.bounds.neighbor c hcS x hxS hnear
  have ha := start_forward_partial hg.op hg.holomorphic hΩ
  have hv := h.lift.lift.an x hxS
  have hd : deriv (fun u => L₁ L (V c) (V u)) x =
      deriv V x * L₁₂ L (V c) (V x) := by
    rw [mul_comm]
    exact (ha.differentiableAt.hasDerivAt.comp x
      hv.differentiableAt.hasDerivAt).deriv
  refine ⟨ha.comp hv, hd, ?_⟩
  rw [hd, norm_mul, pow_two]
  exact mul_le_mul (h.bounds.speed x hxS).2.1 hmix
    (norm_nonneg _) (le_trans zero_le_one h.hm)

theorem start_forward (hg : Generating F U Ω L) (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) :
    let p := step L V A R Z α t
    ∀ y ∈ strip (S/4), ‖p.forwardRem y‖ ≤ (8*M^3/S)*‖p.D y‖^2 := by
  intro p y hy
  have hs := h.hs
  have hM : 0 ≤ M := le_trans zero_le_one h.hm
  have hy' : y ∈ strip (S/2) := by
    change |y.im| ≤ S/4 at hy
    change |y.im| ≤ S/2
    linarith
  have hc : p.g y ∈ strip (3*S/4) := hm.g y hy'
  have hcS : p.g y ∈ strip S := by
    have hc' : |(p.g y).im| ≤ 3*S/4 := hc
    change |(p.g y).im| ≤ S
    linarith
  have hv : ‖deriv V (p.g y)‖ ≤ M :=
    (h.bounds.speed (p.g y) hcS).2.1
  have hd : ‖p.D y‖ ≤ S/8 := by
    refine (hm.diff y hy').1.trans ?_
    have hsq : S^2 ≤ S := by
      simpa only [pow_two, one_mul] using
        mul_le_mul_of_nonneg_right h.hs1 h.hs.le
    have hfit := mul_le_mul_of_nonneg_right h.fit (sq_nonneg S)
    linarith only [hs, hsq, hfit]
  let z := p.g y + (α : ℂ)
  let f : Fn := fun x => L₁ L (V (p.g y)) (V x)
  have hball := start_forward_disk hg h hc
  have hz : z ∈ Metric.closedBall z (2*(S/8)) :=
    Metric.mem_closedBall_self (by positivity)
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall z (2*(S/8))) := by
    intro x hx
    exact (hball x hx).1
  have hb : ∀ x ∈ Metric.closedBall z (2*(S/8)), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    exact (hball x hx).2.2
  have hder : deriv f z = deriv V z * L₁₂ L (V (p.g y)) (V z) :=
    (hball z hz).2.1
  have hrem := disk_remainder (f := f) (z := z) (w := p.D y)
    (d := S/8) (M := M^2) (by positivity) ha hb hd
  rw [hder] at hrem
  change ‖deriv V (p.g y) *
    (f (z + p.D y) - f z -
      deriv V z * L₁₂ L (V (p.g y)) (V z) * p.D y)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ M * (M^2 / (S/8) * ‖p.D y‖^2) :=
      mul_le_mul hv hrem (norm_nonneg _) hM
    _ = (8*M^3/S)*‖p.D y‖^2 := by
      field_simp <;> ring

end Origin

end TwistBand
