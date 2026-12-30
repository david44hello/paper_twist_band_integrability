-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartForward
public import TwistBand.StartBackward

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}

private lemma slab_directional_deriv
    {L : ComplexPlane → ℂ} {P : ℂ → ComplexPlane} {u : ComplexPlane} {c : ℂ}
    (hp : HasDerivAt P u c)
    (hd : DifferentiableAt ℂ (fderiv ℂ L) (P c))
    (w : ComplexPlane) :
    HasDerivAt (fun x => fderiv ℂ L (P x) w)
      (fderiv ℂ (fderiv ℂ L) (P c) u w) c := by
  have hcomp : HasDerivAt (fun x => fderiv ℂ L (P x))
      (fderiv ℂ (fderiv ℂ L) (P c) u) c :=
    hd.hasFDerivAt.comp_hasDerivAt c hp
  exact (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp_hasDerivAt c hcomp

private lemma slab_backward_mixed
    {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) {x b : ℂ} (hxb : (x,b) ∈ Ω) :
    HasDerivAt (fun u => L₂ L u b) (L₁₂ L x b) x := by
  have ha := gen.holomorphic (x,b) hxb
  have hd : DifferentiableAt ℂ (fderiv ℂ L) (x,b) :=
    ha.fderiv.differentiableAt
  have hc : ContDiffAt ℂ (minSmoothness ℂ 2) L (x,b) := by
    apply ha.contDiffAt
  have hp : HasDerivAt (fun u : ℂ => (u,b)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x b)
  have hq : HasDerivAt (fun u : ℂ => (x,u)) (0,1) b :=
    (hasDerivAt_const b x).prodMk (hasDerivAt_id' b)
  have hΩ : ∀ᶠ z in 𝓝 (x,b), z ∈ Ω := gen.op.mem_nhds hxb
  have hpt : Tendsto (fun u : ℂ => (u,b)) (𝓝 x) (𝓝 (x,b)) :=
    hp.continuousAt
  have hqt : Tendsto (fun u : ℂ => (x,u)) (𝓝 b) (𝓝 (x,b)) :=
    hq.continuousAt
  have h₂ : HasDerivAt (fun u => L₂ L u b)
      (fderiv ℂ (fderiv ℂ L) (x,b) (1,0) (0,1)) x := by
    refine (slab_directional_deriv (L := L) hp hd (0,1)).congr_of_eventuallyEq ?_
    filter_upwards [hpt.eventually hΩ] with u hu
    exact (Phase.partials_at (gen.holomorphic (u,b) hu).differentiableAt).2
  have h₁ : HasDerivAt (L₁ L x)
      (fderiv ℂ (fderiv ℂ L) (x,b) (0,1) (1,0)) b := by
    refine (slab_directional_deriv (L := L) hq hd (1,0)).congr_of_eventuallyEq ?_
    filter_upwards [hqt.eventually hΩ] with u hu
    exact (Phase.partials_at (gen.holomorphic (x,u) hu).differentiableAt).1
  have hsymm :
      fderiv ℂ (fderiv ℂ L) (x,b) (0,1) (1,0) =
        fderiv ℂ (fderiv ℂ L) (x,b) (1,0) (0,1) :=
    hc.isSymmSndFDerivAt le_rfl (0,1) (1,0)
  unfold L₁₂
  rw [h₁.deriv, hsymm]
  exact h₂

private lemma slab_backward_analytic
    {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) {x b : ℂ} (hxb : (x,b) ∈ Ω) :
    AnalyticAt ℂ (fun u => L₂ L u b) x := by
  have ho : IsOpen {u : ℂ | (u,b) ∈ Ω} :=
    gen.op.preimage (show Continuous (fun u : ℂ => (u,b)) by fun_prop)
  have hd : DifferentiableOn ℂ (fun u => L₂ L u b) {u : ℂ | (u,b) ∈ Ω} := by
    intro u hu
    exact (slab_backward_mixed gen (x := u) (b := b) hu).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd ho x hxb

private lemma slab_backward_edge
    (h : Data p Ω r a s e M k)
    {c x : ℂ} (hc : c ∈ strip (r+a))
    (hx : x ∈ Metric.closedBall (c-p.b) (2*a)) :
    x ∈ strip (r+8*a) ∧
    (p.V x, p.V c) ∈ Ω ∧
    ‖L₁₂ p.L (p.V x) (p.V c)‖ ≤ M := by
  have hc' : |c.im| ≤ r+a := hc
  have hcw : c ∈ strip (r+8*a) := by
    change |c.im| ≤ r+8*a
    linarith only [hc', h.ha]
  have hz : |(c-p.b).im| ≤ r+2*a := by
    rw [h.same, Complex.sub_im]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hc', abs_le.mp h.shift, h.ha]
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have him := (Complex.abs_im_le_norm (x-(c-p.b))).trans hx
  rw [Complex.sub_im] at him
  have hxw : x ∈ strip (r+8*a) := by
    change |x.im| ≤ r+8*a
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp him, abs_le.mp hz, h.ha]
  refine ⟨hxw, h.edge x hxw c hcw ?_⟩
  have heq : c-(x+p.t) = (c-p.b)-x := by
    rw [h.same]
    ring
  rw [heq, norm_sub_rev]
  exact hx

private lemma slab_backward_disk
    (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L)
    {c x : ℂ} (hc : c ∈ strip (r+a))
    (hx : x ∈ Metric.closedBall (c-p.b) (2*a)) :
    AnalyticAt ℂ (fun u => L₂ p.L (p.V u) (p.V c)) x ∧
    deriv (fun u => L₂ p.L (p.V u) (p.V c)) x =
      deriv p.V x * L₁₂ p.L (p.V x) (p.V c) ∧
    ‖deriv (fun u => L₂ p.L (p.V u) (p.V c)) x‖ ≤ M^2 := by
  obtain ⟨hxw, hmem, hmix⟩ := slab_backward_edge h hc hx
  have hv := h.v x hxw
  have hd : HasDerivAt (fun u => L₂ p.L (p.V u) (p.V c))
      (deriv p.V x * L₁₂ p.L (p.V x) (p.V c)) x := by
    simpa only [Function.comp_def, mul_comm] using
      (slab_backward_mixed gen hmem).comp x hv.differentiableAt.hasDerivAt
  refine ⟨(slab_backward_analytic gen hmem).comp hv, hd.deriv, ?_⟩
  rw [hd.deriv, norm_mul, pow_two]
  exact mul_le_mul (h.bound x hxw) hmix (norm_nonneg _) (by linarith [h.hm])

theorem backward_bound (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L) (y : ℂ) (hy : y ∈ strip r)
    (hg : p.g y ∈ strip (r+a)) (hD : ‖p.D (y-p.t)‖ ≤ a) :
    ‖p.backwardRem y‖ ≤ (M^3/a)*‖back p.t p.D y‖^2 := by
  let c := p.g y
  let z := c-p.b
  let D := p.D (y-p.t)
  let f : ℂ → ℂ := fun u => L₂ p.L (p.V u) (p.V c)
  have hc : c ∈ strip (r+a) := hg
  have hcw : c ∈ strip (r+8*a) := by
    have hc' : |c.im| ≤ r+a := hc
    change |c.im| ≤ r+8*a
    linarith only [hc', h.ha]
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall z (2*a)) := by
    intro x hx
    exact (slab_backward_disk h gen hc hx).1
  have hb : ∀ x ∈ Metric.closedBall z (2*a), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    exact (slab_backward_disk h gen hc hx).2.2
  have hz : z ∈ Metric.closedBall z (2*a) :=
    Metric.mem_closedBall_self (by linarith [h.ha])
  have hder : deriv f z = deriv p.V z * L₁₂ p.L (p.V z) (p.V c) :=
    (slab_backward_disk h gen hc hz).2.1
  have hw : ‖-D‖ ≤ a := by
    rw [norm_neg]
    exact hD
  have ht := disk_remainder (f := f) (z := z) (w := -D)
    (M := M^2) h.ha hf hb hw
  rw [hder, ← sub_eq_add_neg, mul_neg, sub_neg_eq_add, norm_neg] at ht
  change ‖deriv p.V c *
      (f (z-D) - f z + deriv p.V z * L₁₂ p.L (p.V z) (p.V c) * D)‖ ≤
    (M^3/a)*‖D‖^2
  rw [norm_mul]
  calc
    _ ≤ M * (M^2/a * ‖D‖^2) :=
      mul_le_mul (h.bound c hcw) ht (norm_nonneg _) (by linarith [h.hm])
    _ = (M^3/a)*‖D‖^2 := by ring

end Slab

end TwistBand
