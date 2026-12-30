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

private lemma node_forward_partial
    {L : ComplexPlane → ℂ} {a b : ℂ}
    (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ L Ω)
    (hab : (a,b) ∈ Ω) :
    AnalyticAt ℂ (L₁ L a) b := by
  have hline : AnalyticAt ℂ (fun w : ℂ => (a,w)) b := by
    first
    | exact analyticAt_const.prodMk analyticAt_id
    | fun_prop
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((1,0) : ComplexPlane)
  have hev : AnalyticAt ℂ ev (fderiv ℂ L (a,b)) := by
    apply ContinuousLinearMap.analyticAt
  have hD : AnalyticAt ℂ
      (fun q : ComplexPlane => fderiv ℂ L q (1,0)) (a,b) :=
    hev.comp (ha (a,b) hab).fderiv
  have he : AnalyticAt ℂ (fun w : ℂ => fderiv ℂ L (a,w) (1,0)) b :=
    hD.comp hline
  have hmem : ∀ᶠ w : ℂ in 𝓝 b, (a,w) ∈ Ω :=
    hline.continuousAt (ho.mem_nhds hab)
  have heq : (fun w : ℂ => fderiv ℂ L (a,w) (1,0)) =ᶠ[𝓝 b] L₁ L a := by
    filter_upwards [hmem] with w hw
    exact (Phase.partials_at (ha (a,w) hw).differentiableAt).1.symm
  exact he.congr heq

private lemma node_forward_widen
    (h : Bounds p Ω r d M) {z : ℂ} (hz : z ∈ strip (r+d)) :
    z ∈ strip (r+8*d) := by
  change |z.im| ≤ r + d at hz
  change |z.im| ≤ r + 8*d
  linarith [h.hd]

private lemma node_forward_disk
    (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    {z : ℂ} (hz : z ∈ strip (r+d))
    (x : ℂ) (hx : x ∈ Metric.closedBall (z+p.t) (2*d)) :
    AnalyticAt ℂ (fun w => L₁ p.L (p.V z) (p.V w)) x ∧
    deriv (fun w => L₁ p.L (p.V z) (p.V w)) x =
      deriv p.V x * L₁₂ p.L (p.V z) (p.V x) ∧
    ‖deriv (fun w => L₁ p.L (p.V z) (p.V w)) x‖ ≤ M^2 := by
  have hz' := node_forward_widen h hz
  have hx' : ‖x - (z+p.t)‖ ≤ 2*d := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hi : |x.im - z.im| ≤ 2*d := by
    simpa only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
      using (Complex.abs_im_le_norm (x - (z+p.t))).trans hx'
  have hxs : x ∈ strip (r+8*d) := by
    change |z.im| ≤ r+d at hz
    change |x.im| ≤ r+8*d
    calc
      |x.im| = |(x.im - z.im) + z.im| := by rw [sub_add_cancel]
      _ ≤ |x.im - z.im| + |z.im| := abs_add_le _ _
      _ ≤ 2*d + (r+d) := add_le_add hi hz
      _ ≤ r+8*d := by linarith [h.hd]
  obtain ⟨hedge, hmixed⟩ := h.edge z hz' x hxs hx'
  have hL := node_forward_partial gen.op gen.holomorphic hedge
  have hV := h.lift x hxs
  have hd : deriv (fun w => L₁ p.L (p.V z) (p.V w)) x =
      deriv p.V x * L₁₂ p.L (p.V z) (p.V x) := by
    change deriv (L₁ p.L (p.V z) ∘ p.V) x =
      deriv p.V x * deriv (L₁ p.L (p.V z)) (p.V x)
    rw [mul_comm]
    exact (hL.differentiableAt.hasDerivAt.comp x
      hV.differentiableAt.hasDerivAt).deriv
  refine ⟨hL.comp hV, hd, ?_⟩
  rw [hd, norm_mul, pow_two]
  exact mul_le_mul (h.speed x hxs).2.1 hmixed
    (norm_nonneg _) (zero_le_one.trans h.hm)

theorem taylor_plus (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    {z v : ℂ} (hz : z ∈ strip (r+d)) (hv : ‖v‖ ≤ d) :
    ‖p.fp z v‖ ≤ M^3/d * ‖v‖^2 := by
  let f : ℂ → ℂ := fun w => L₁ p.L (p.V z) (p.V w)
  have hf := node_forward_disk h gen hz
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall (z+p.t) (2*d)) :=
    fun x hx => (hf x hx).1
  have hb : ∀ x ∈ Metric.closedBall (z+p.t) (2*d), ‖deriv f x‖ ≤ M^2 :=
    fun x hx => (hf x hx).2.2
  have ht := disk_remainder h.hd ha hb hv
  have hc : z + (p.t : ℂ) ∈ Metric.closedBall (z+p.t) (2*d) :=
    Metric.mem_closedBall_self (by linarith [h.hd])
  have hder : deriv f (z+p.t) =
      deriv p.V (z+p.t) * L₁₂ p.L (p.V z) (p.V (z+p.t)) :=
    (hf _ hc).2.1
  have heq : p.fp z v =
      deriv p.V z * (f (z+p.t+v) - f (z+p.t) - deriv f (z+p.t) * v) := by
    rw [hder]
    simp only [Problem.fp, Problem.a, coeff, f]
    ring
  have hs : ‖deriv p.V z‖ ≤ M :=
    (h.speed z (node_forward_widen h hz)).2.1
  rw [heq, norm_mul]
  calc
    _ ≤ M * (M^2/d * ‖v‖^2) :=
      mul_le_mul hs ht (norm_nonneg _) (zero_le_one.trans h.hm)
    _ = M^3/d * ‖v‖^2 := by ring

end Node

end TwistBand
