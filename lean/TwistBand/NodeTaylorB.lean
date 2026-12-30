-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeExpansion
public import TwistBand.SlabTaylorF
public import TwistBand.SlabTaylorB

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma node_directional_deriv
    {L : ComplexPlane → ℂ} {P : ℂ → ComplexPlane} {a : ComplexPlane} {x : ℂ}
    (hp : HasDerivAt P a x)
    (hd : DifferentiableAt ℂ (fderiv ℂ L) (P x))
    (w : ComplexPlane) :
    HasDerivAt (fun s => fderiv ℂ L (P s) w)
      (fderiv ℂ (fderiv ℂ L) (P x) a w) x := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ w
  exact ev.hasFDerivAt.comp_hasDerivAt x
    (hd.hasFDerivAt.comp_hasDerivAt x hp)

private lemma node_backward_mixed
    {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) {x B : ℂ} (hxB : (x,B) ∈ Ω) :
    HasDerivAt (fun a => L₂ L a B) (L₁₂ L x B) x := by
  have ha : AnalyticAt ℂ L (x,B) := gen.holomorphic (x,B) hxB
  have hd : DifferentiableAt ℂ (fderiv ℂ L) (x,B) :=
    ha.fderiv.differentiableAt
  have hc : ContDiffAt ℂ (minSmoothness ℂ 2) L (x,B) := by
    apply ha.contDiffAt
  have hs : IsSymmSndFDerivAt ℂ L (x,B) :=
    hc.isSymmSndFDerivAt le_rfl
  have hX : HasDerivAt (fun a : ℂ => (a,B)) ((1,0) : ComplexPlane) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x B)
  have hB : HasDerivAt (fun a : ℂ => (x,a)) ((0,1) : ComplexPlane) B :=
    (hasDerivAt_const B x).prodMk (hasDerivAt_id' B)
  have h₁ : HasDerivAt (L₁ L x)
      (fderiv ℂ (fderiv ℂ L) (x,B) (0,1) (1,0)) B := by
    refine (node_directional_deriv (L := L) hB hd (1,0)).congr_of_eventuallyEq ?_
    filter_upwards [hB.continuousAt (gen.op.mem_nhds hxB)] with t ht
    exact (Phase.partials_at (L := L) (x := x) (z := t)
      (gen.holomorphic (x,t) ht).differentiableAt).1
  have h₂ : HasDerivAt (fun a => L₂ L a B)
      (fderiv ℂ (fderiv ℂ L) (x,B) (1,0) (0,1)) x := by
    refine (node_directional_deriv (L := L) hX hd (0,1)).congr_of_eventuallyEq ?_
    filter_upwards [hX.continuousAt (gen.op.mem_nhds hxB)] with t ht
    exact (Phase.partials_at (L := L) (x := t) (z := B)
      (gen.holomorphic (t,B) ht).differentiableAt).2
  have hm : L₁₂ L x B =
      fderiv ℂ (fderiv ℂ L) (x,B) (1,0) (0,1) :=
    h₁.deriv.trans (hs (0,1) (1,0))
  rw [hm]
  exact h₂

private lemma node_backward_analytic
    {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) {x B : ℂ} (hxB : (x,B) ∈ Ω) :
    AnalyticAt ℂ (fun a => L₂ L a B) x := by
  let S := (fun a : ℂ => (a,B)) ⁻¹' Ω
  have ho : IsOpen S := by
    exact gen.op.preimage (by fun_prop : Continuous (fun a : ℂ => (a,B)))
  have hd : DifferentiableOn ℂ (fun a => L₂ L a B) S := by
    intro a ha
    exact (node_backward_mixed gen (x := a) (B := B) ha).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd ho x hxB

private lemma node_backward_widen
    {z : ℂ} (hd : 0 < d) (hz : z ∈ strip (r+d)) :
    z ∈ strip (r+8*d) := by
  change |z.im| ≤ r+d at hz
  change |z.im| ≤ r+8*d
  linarith

private lemma node_backward_edge
    (h : Bounds p Ω r d M)
    {z x : ℂ} (hz : z ∈ strip (r+d))
    (hx : x ∈ Metric.closedBall (z-p.t) (2*d)) :
    x ∈ strip (r+8*d) ∧
    (p.V x,p.V z) ∈ Ω ∧
    ‖L₁₂ p.L (p.V x) (p.V z)‖ ≤ M := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hi := (Complex.abs_im_le_norm (x - (z - (p.t : ℂ)))).trans hx
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  have hx' : x ∈ strip (r+8*d) := by
    change |z.im| ≤ r+d at hz
    change |x.im| ≤ r+8*d
    rw [abs_le] at hz hi ⊢
    constructor <;> linarith [h.hd]
  have he : ‖z-(x+p.t)‖ ≤ 2*d := by
    rw [show z - (x + (p.t : ℂ)) = -(x - (z - (p.t : ℂ))) by ring,
      norm_neg]
    exact hx
  exact ⟨hx', h.edge x hx' z (node_backward_widen h.hd hz) he⟩

private lemma node_backward_disk
    (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    {z x : ℂ} (hz : z ∈ strip (r+d))
    (hx : x ∈ Metric.closedBall (z-p.t) (2*d)) :
    AnalyticAt ℂ (fun a => L₂ p.L (p.V a) (p.V z)) x ∧
    deriv (fun a => L₂ p.L (p.V a) (p.V z)) x =
      deriv p.V x * L₁₂ p.L (p.V x) (p.V z) ∧
    ‖deriv (fun a => L₂ p.L (p.V a) (p.V z)) x‖ ≤ M^2 := by
  obtain ⟨hx', he, hm⟩ := node_backward_edge h hz hx
  have ha := h.lift x hx'
  have hd : HasDerivAt (fun a => L₂ p.L (p.V a) (p.V z))
      (deriv p.V x * L₁₂ p.L (p.V x) (p.V z)) x := by
    simpa only [Function.comp_def, mul_comm] using
      (node_backward_mixed gen he).comp x ha.differentiableAt.hasDerivAt
  refine ⟨(node_backward_analytic gen he).comp ha, hd.deriv, ?_⟩
  rw [hd.deriv, norm_mul, sq]
  exact mul_le_mul (h.speed x hx').2.1 hm (norm_nonneg _)
    (le_trans zero_le_one h.hm)

theorem taylor_minus (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    {z v : ℂ} (hz : z ∈ strip (r+d)) (hv : ‖v‖ ≤ d) :
    ‖p.fm z v‖ ≤ M^3/d * ‖v‖^2 := by
  let a : ℂ := z - p.t
  let f : ℂ → ℂ := fun x => L₂ p.L (p.V x) (p.V z)
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall a (2*d)) := by
    intro x hx
    exact (node_backward_disk h gen hz hx).1
  have hb : ∀ x ∈ Metric.closedBall a (2*d), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    exact (node_backward_disk h gen hz hx).2.2
  have hc : a ∈ Metric.closedBall a (2*d) :=
    Metric.mem_closedBall_self (by linarith [h.hd])
  have hf : deriv f a = deriv p.V a * L₁₂ p.L (p.V a) (p.V z) :=
    (node_backward_disk h gen hz hc).2.1
  have hneg : ‖-v‖ ≤ d := by
    rw [norm_neg]
    exact hv
  have ht := disk_remainder (f := f) (z := a) (w := -v)
    (M := M^2) h.hd ha hb hneg
  rw [norm_neg] at ht
  have hw : p.a a = deriv p.V z * deriv f a := by
    rw [hf]
    dsimp only [Problem.a, coeff, a]
    rw [sub_add_cancel]
    ring
  have he : p.fm z v =
      deriv p.V z * (f (a + -v) - f a - deriv f a * (-v)) := by
    change deriv p.V z * (f (a-v) - f a) + p.a a * v = _
    rw [hw, sub_eq_add_neg a v]
    ring
  have hs : ‖deriv p.V z‖ ≤ M :=
    (h.speed z (node_backward_widen h.hd hz)).2.1
  rw [he, norm_mul]
  calc
    _ ≤ M * (M^2/d * ‖v‖^2) :=
      mul_le_mul hs ht (norm_nonneg _) (le_trans zero_le_one h.hm)
    _ = M^3/d * ‖v‖^2 := by ring

end Node

end TwistBand
