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

private lemma forward_eval
    {g : ℂ → (ComplexPlane →L[ℂ] ℂ)} {b : ℂ}
    (hg : AnalyticAt ℂ g b) :
    AnalyticAt ℂ (fun z => g z (1,0)) b := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.id ℂ (ComplexPlane →L[ℂ] ℂ)).flip (1,0)
  have hev : AnalyticAt ℂ ev (g b) := by
    apply ContinuousLinearMap.analyticAt
  change AnalyticAt ℂ (ev ∘ g) b
  exact hev.comp hg

private lemma forward_partial {L : ComplexPlane → ℂ} {u b : ℂ}
    (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ L Ω)
    (hub : (u,b) ∈ Ω) :
    AnalyticAt ℂ (L₁ L u) b := by
  have hi : AnalyticAt ℂ (fun z : ℂ => (u,z)) b := by
    first
    | exact analyticAt_const.prodMk analyticAt_id
    | exact analyticAt_const.prod analyticAt_id
    | fun_prop
  have hd : AnalyticAt ℂ (fun z : ℂ => fderiv ℂ L (u,z)) b :=
    (ha (u,b) hub).fderiv.comp hi
  have hf : AnalyticAt ℂ (fun z : ℂ => fderiv ℂ L (u,z) (1,0)) b :=
    forward_eval hd
  have ht : Tendsto (fun z : ℂ => (u,z)) (𝓝 b) (𝓝 (u,b)) :=
    hi.continuousAt
  have hmem : ∀ᶠ z : ℂ in 𝓝 b, (u,z) ∈ Ω :=
    ht (ho.mem_nhds hub)
  have heq : (fun z : ℂ => fderiv ℂ L (u,z) (1,0)) =ᶠ[𝓝 b] L₁ L u := by
    filter_upwards [hmem] with z hz
    exact (Phase.partials_at (ha (u,z) hz).differentiableAt).1.symm
  first
  | exact hf.congr heq
  | exact hf.congr heq.symm

private lemma forward_disk
    (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L)
    {c : ℂ} (hc : c ∈ strip (r+a))
    (x : ℂ) (hx : x ∈ Metric.closedBall (c+p.b) (2*a)) :
    AnalyticAt ℂ (fun u => L₁ p.L (p.V c) (p.V u)) x ∧
    deriv (fun u => L₁ p.L (p.V c) (p.V u)) x =
      deriv p.V x * L₁₂ p.L (p.V c) (p.V x) ∧
    ‖deriv (fun u => L₁ p.L (p.V c) (p.V u)) x‖ ≤ M^2 := by
  rw [Metric.mem_closedBall, dist_eq_norm, h.same] at hx
  change |c.im| ≤ r+a at hc
  have hc' : c ∈ strip (r+8*a) := by
    change |c.im| ≤ r+8*a
    linarith only [hc, h.ha]
  have hx' : x ∈ strip (r+8*a) := by
    change |x.im| ≤ r+8*a
    have hd := (Complex.abs_im_le_norm (x-(c+p.t))).trans hx
    rw [Complex.sub_im, Complex.add_im] at hd
    have hs := h.shift
    rw [abs_le] at hc hs hd ⊢
    constructor <;> linarith only [hc.1, hc.2, hs.1, hs.2, hd.1, hd.2, h.ha]
  obtain ⟨hmem, hmix⟩ := h.edge c hc' x hx' hx
  have hv := h.v x hx'
  have hp := forward_partial gen.op gen.holomorphic hmem
  have hder :
      deriv (fun u => L₁ p.L (p.V c) (p.V u)) x =
        deriv p.V x * L₁₂ p.L (p.V c) (p.V x) := by
    change deriv (L₁ p.L (p.V c) ∘ p.V) x =
      deriv p.V x * deriv (L₁ p.L (p.V c)) (p.V x)
    rw [deriv_comp x hp.differentiableAt hv.differentiableAt]
    exact mul_comm _ _
  refine ⟨hp.comp hv, hder, ?_⟩
  rw [hder, norm_mul, pow_two]
  exact mul_le_mul (h.bound x hx') hmix (norm_nonneg _) (zero_le_one.trans h.hm)

theorem forward (h : Data p Ω r a s e M k) (gen : Generating F U Ω p.L) (y : ℂ) (hy : y ∈ strip r)
    (hg : p.g y ∈ strip (r+a)) (hD : ‖p.D y‖ ≤ a) :
    ‖p.forwardRem y‖ ≤ (M^3/a)*‖p.D y‖^2 := by
  let c := p.g y
  let z := c + p.b
  let f : ℂ → ℂ := fun u => L₁ p.L (p.V c) (p.V u)
  have hc : c ∈ strip (r+8*a) := by
    change |(p.g y).im| ≤ r+8*a
    change |(p.g y).im| ≤ r+a at hg
    linarith only [hg, h.ha]
  have hdisk := forward_disk h gen hg
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall z (2*a)) := by
    intro x hx
    exact (hdisk x hx).1
  have hb : ∀ x ∈ Metric.closedBall z (2*a), ‖deriv f x‖ ≤ M^2 := by
    intro x hx
    exact (hdisk x hx).2.2
  have hz : z ∈ Metric.closedBall z (2*a) :=
    Metric.mem_closedBall_self (by linarith only [h.ha])
  have hder : deriv f z = deriv p.V z * L₁₂ p.L (p.V c) (p.V z) :=
    (hdisk z hz).2.1
  have ht := disk_remainder h.ha hf hb hD
  rw [hder] at ht
  unfold Phase.Step.forwardRem
  rw [norm_mul]
  calc
    _ ≤ M * (M^2/a * ‖p.D y‖^2) :=
      mul_le_mul (h.bound c hc) ht (norm_nonneg _) (zero_le_one.trans h.hm)
    _ = (M^3/a)*‖p.D y‖^2 := by ring

end Slab

end TwistBand
