-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma tilt_forward_eval
    {g : ℂ → (ComplexPlane →L[ℂ] ℂ)} {b : ℂ}
    (hg : AnalyticAt ℂ g b) :
    AnalyticAt ℂ (fun z => g z (1,0)) b := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((1,0) : ComplexPlane)
  have he : AnalyticAt ℂ ev (g b) := by
    apply ContinuousLinearMap.analyticAt
  exact he.comp hg

private lemma tilt_forward_partial {u b : ℂ}
    (gen : Generating F U Ω L) (hub : (u,b) ∈ Ω) :
    AnalyticAt ℂ (L₁ L u) b := by
  have hi : AnalyticAt ℂ (fun z : ℂ => (u,z)) b := by
    first
    | apply AnalyticAt.prodMk
    | apply AnalyticAt.prod
    · apply analyticAt_const
    · apply analyticAt_id
  have hf : AnalyticAt ℂ (fun z : ℂ => fderiv ℂ L (u,z)) b :=
    (gen.holomorphic _ hub).fderiv.comp hi
  have he := tilt_forward_eval hf
  have hmem : ∀ᶠ z : ℂ in 𝓝 b, (u,z) ∈ Ω :=
    hi.continuousAt.eventually (gen.op.eventually_mem hub)
  have heq : (fun z : ℂ => fderiv ℂ L (u,z) (1,0)) =ᶠ[𝓝 b] L₁ L u := by
    filter_upwards [hmem] with z hz
    exact (Phase.partials_at (gen.holomorphic _ hz).differentiableAt).1.symm
  exact he.congr heq

private lemma tilt_forward_slice
    (p : Patch L Ω γ S V α r' d δ M)
    (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt V t) (strip r') := by
  first
  | exact slice_shape p.lift ht
  | exact (slice_shape p.lift ht).1
  | exact (slice_shape p.lift ht).an
  | intro u hu
    let ι : ℂ → ComplexPlane := fun z => (z,t)
    have hi : AnalyticAt ℂ ι u := by
      change AnalyticAt ℂ (fun z : ℂ => (z,t)) u
      first
      | apply AnalyticAt.prodMk
      | apply AnalyticAt.prod
      · apply analyticAt_id
      · apply analyticAt_const
    have hbox : (u,t) ∈ closedBox α r' d := ⟨hu,ht⟩
    have ha : AnalyticAt ℂ (Function.uncurry V) (ι u) :=
      p.lift.analytic (u,t) hbox
    change AnalyticAt ℂ (Function.uncurry V ∘ ι) u
    exact ha.comp hi

private lemma tilt_forward_speed
    (p : Patch L Ω γ S V α r' d δ M)
    (ht : ‖t-(α:ℂ)‖ ≤ d) {u : ℂ} (hu : u ∈ strip r') :
    ‖deriv (sectionAt V t) u‖ ≤ M := by
  have hbox : (u,t) ∈ closedBox α r' d := ⟨hu,ht⟩
  change ‖Joint.slope V u t‖ ≤ M
  exact (p.speed (u,t) hbox).2.1

private lemma tilt_forward_edge
    (p : Patch L Ω γ S V α r' d δ M)
    (ht : ‖t-(α:ℂ)‖ ≤ d) {g u : ℂ}
    (hg : g ∈ strip r') (hu : u ∈ strip r')
    (hdist : ‖u-(g+t)‖ ≤ 2*δ) :
    (V g t,V u t) ∈ Ω ∧ ‖L₁₂ L (V g t) (V u t)‖ ≤ M := by
  have hgt : (g,t) ∈ closedBox α r' d := ⟨hg,ht⟩
  have he := p.edge (g,t) hgt u hu hdist
  exact ⟨he.1, he.2.1⟩

private lemma tilt_forward_disk
    (gen : Generating F U Ω L)
    {f : ℂ → ℂ} {g u : ℂ}
    (ha : AnalyticAt ℂ f u)
    (hb : ‖deriv f u‖ ≤ M)
    (hedge : (f g,f u) ∈ Ω ∧ ‖L₁₂ L (f g) (f u)‖ ≤ M) :
    AnalyticAt ℂ (fun z => L₁ L (f g) (f z)) u ∧
    deriv (fun z => L₁ L (f g) (f z)) u =
      deriv f u * L₁₂ L (f g) (f u) ∧
    ‖deriv (fun z => L₁ L (f g) (f z)) u‖ ≤ M^2 := by
  have hp := tilt_forward_partial gen hedge.1
  have he : deriv (fun z => L₁ L (f g) (f z)) u =
      deriv f u * L₁₂ L (f g) (f u) := by
    rw [mul_comm]
    exact (hp.differentiableAt.hasDerivAt.comp u
      ha.differentiableAt.hasDerivAt).deriv
  refine ⟨hp.comp ha, he, ?_⟩
  rw [he, norm_mul, sq]
  exact mul_le_mul hb hedge.2 (norm_nonneg _) ((norm_nonneg _).trans hb)

private lemma tilt_forward_taylor
    (gen : Generating F U Ω L)
    {f : ℂ → ℂ} {g z w : ℂ}
    (hd : 0 < δ) (hw : ‖w‖ ≤ δ)
    (hg : ‖deriv f g‖ ≤ M)
    (hball : ∀ u ∈ Metric.closedBall z (2*δ),
      AnalyticAt ℂ f u ∧ ‖deriv f u‖ ≤ M ∧
      (f g,f u) ∈ Ω ∧ ‖L₁₂ L (f g) (f u)‖ ≤ M) :
    ‖deriv f g *
      (L₁ L (f g) (f (z+w)) - L₁ L (f g) (f z) -
        deriv f z * L₁₂ L (f g) (f z) * w)‖ ≤
      M^3/δ * ‖w‖^2 := by
  let G : ℂ → ℂ := fun u => L₁ L (f g) (f u)
  have hG : ∀ u ∈ Metric.closedBall z (2*δ),
      AnalyticAt ℂ G u ∧
      deriv G u = deriv f u * L₁₂ L (f g) (f u) ∧
      ‖deriv G u‖ ≤ M^2 := by
    intro u hu
    obtain ⟨ha,hb,he⟩ := hball u hu
    exact tilt_forward_disk (g := g) gen ha hb he
  have ha : AnalyticOnNhd ℂ G (Metric.closedBall z (2*δ)) :=
    fun u hu => (hG u hu).1
  have hb : ∀ u ∈ Metric.closedBall z (2*δ), ‖deriv G u‖ ≤ M^2 :=
    fun u hu => (hG u hu).2.2
  have hr := disk_remainder hd ha hb hw
  have hz : z ∈ Metric.closedBall z (2*δ) :=
    Metric.mem_closedBall_self (by positivity)
  rw [(hG z hz).2.1] at hr
  rw [norm_mul]
  calc
    _ ≤ M * (M^2/δ * ‖w‖^2) :=
      mul_le_mul hg hr (norm_nonneg _) ((norm_nonneg _).trans hg)
    _ = M^3/δ * ‖w‖^2 := by ring

theorem forward_remainder (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r' d δ M) (hd : 0 < δ) (hr : r+4*δ ≤ r')
    {y : ℂ} (hy : (y,t) ∈ box α r d 1) (hW : ‖W y t‖ ≤ δ)
    (hu : ‖increment W y t‖ ≤ δ) :
    ‖(trialStep L V W t).forwardRem y‖ ≤ M^3/δ * ‖increment W y t‖^2 := by
  let P := trialStep L V W t
  let g := y + W y t
  have ht : ‖t-(α:ℂ)‖ ≤ d := hy.2
  have hy' : |y.im| + |t.im| ≤ r := by
    simpa only [one_mul] using hy.1
  have hgim : |g.im| + |t.im| ≤ r+δ := by
    dsimp only [g, Complex.add_im]
    linarith only [hy', hW, Complex.abs_im_le_norm (W y t),
      abs_add_le y.im (W y t).im]
  have hg : g ∈ strip r' := by
    change |g.im| ≤ r'
    linarith only [hgim, abs_nonneg t.im, hd, hr]
  have hgt : g+t ∈ strip (r+2*δ) := by
    change |(g+t).im| ≤ r+2*δ
    rw [Complex.add_im]
    linarith only [abs_add_le g.im t.im, hgim, hd]
  have hD : P.D y = increment W y t :=
    congrFun (P.D_same rfl) y
  change ‖P.forwardRem y‖ ≤ M^3/δ * ‖increment W y t‖^2
  unfold Phase.Step.forwardRem
  rw [hD]
  refine tilt_forward_taylor (f := sectionAt V t) (g := g)
    (z := g+t) gen hd hu (tilt_forward_speed p ht hg) ?_
  intro u hball
  have hstrip : u ∈ strip (r+2*δ+2*δ) :=
    phase_closedBall_subset hgt hball
  have hus : u ∈ strip r' := by
    change |u.im| ≤ r+2*δ+2*δ at hstrip
    change |u.im| ≤ r'
    linarith only [hstrip, hr]
  have hdist : ‖u-(g+t)‖ ≤ 2*δ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hball
  exact ⟨tilt_forward_slice p ht u hus, tilt_forward_speed p ht hus,
    tilt_forward_edge p ht hg hus hdist⟩

end Tilt

end TwistBand
