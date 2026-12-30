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

private lemma backward_partial_analytic
    (gen : Generating F U Ω L) {u b : ℂ} (hub : (u,b) ∈ Ω) :
    AnalyticAt ℂ (fun z => L₂ L z b) u := by
  have ho : IsOpen {z : ℂ | (z,b) ∈ Ω} :=
    gen.op.preimage (show Continuous (fun z : ℂ => (z,b)) by fun_prop)
  have hdiff : DifferentiableOn ℂ (fun z => L₂ L z b) {z : ℂ | (z,b) ∈ Ω} := by
    intro z hz
    exact (backward_mixed_derivative gen (a := z) (b := b) hz).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd ho u hub

private lemma backward_disk_data
    (gen : Generating F U Ω L) {f : Fn} {u c : ℂ}
    (ha : AnalyticAt ℂ f u) (hv : ‖deriv f u‖ ≤ M)
    (hedge : (f u,f c) ∈ Ω ∧ ‖L₁₂ L (f u) (f c)‖ ≤ M) :
    AnalyticAt ℂ (fun z => L₂ L (f z) (f c)) u ∧
    deriv (fun z => L₂ L (f z) (f c)) u =
      deriv f u * L₁₂ L (f u) (f c) ∧
    ‖deriv (fun z => L₂ L (f z) (f c)) u‖ ≤ M^2 := by
  have hL := backward_partial_analytic gen hedge.1
  have hder : deriv (fun z => L₂ L (f z) (f c)) u =
      deriv f u * L₁₂ L (f u) (f c) := by
    have hcomp := (backward_mixed_derivative gen hedge.1).comp u
      ha.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using hcomp.deriv
  refine ⟨hL.comp ha, hder, ?_⟩
  rw [hder, norm_mul, sq]
  exact mul_le_mul hv hedge.2 (norm_nonneg _) ((norm_nonneg _).trans hv)

private lemma backward_disk_estimate
    (gen : Generating F U Ω L) {f : Fn} {c t D : ℂ}
    (hd : 0 < δ) (hD : ‖D‖ ≤ δ)
    (hc : ‖deriv f c‖ ≤ M)
    (hball : ∀ u ∈ Metric.closedBall (c-t) (2*δ),
      AnalyticAt ℂ f u ∧ ‖deriv f u‖ ≤ M ∧
      (f u,f c) ∈ Ω ∧ ‖L₁₂ L (f u) (f c)‖ ≤ M) :
    ‖deriv f c *
      (L₂ L (f (c-t-D)) (f c) - L₂ L (f (c-t)) (f c) +
        deriv f (c-t) * L₁₂ L (f (c-t)) (f c) * D)‖ ≤
      M^3/δ * ‖D‖^2 := by
  let G : Fn := fun z => L₂ L (f z) (f c)
  have hG : ∀ u ∈ Metric.closedBall (c-t) (2*δ),
      AnalyticAt ℂ G u ∧
      deriv G u = deriv f u * L₁₂ L (f u) (f c) ∧
      ‖deriv G u‖ ≤ M^2 := by
    intro u hu
    obtain ⟨ha, hv, he⟩ := hball u hu
    exact backward_disk_data gen ha hv he
  have h0 : c-t ∈ Metric.closedBall (c-t) (2*δ) :=
    Metric.mem_closedBall_self (by positivity)
  have hrem := disk_remainder (f := G) (z := c-t) (w := -D) (M := M^2)
    hd (fun u hu => (hG u hu).1) (fun u hu => (hG u hu).2.2)
    (by simpa only [norm_neg] using hD)
  rw [← sub_eq_add_neg (c-t) D, (hG (c-t) h0).2.1, mul_neg,
    sub_neg_eq_add, norm_neg] at hrem
  rw [norm_mul]
  calc
    _ ≤ M * (M^2 / δ * ‖D‖^2) :=
      mul_le_mul hc hrem (norm_nonneg _) ((norm_nonneg _).trans hc)
    _ = M^3 / δ * ‖D‖^2 := by ring

private lemma backward_patch_speed
    (p : Patch L Ω γ S V α r' d δ M)
    (z : ComplexPlane) (hz : z ∈ closedBox α r' d) :
    ‖Joint.slope V z.1 z.2‖ ≤ M := by
  exact (p.speed z hz).2.1

private lemma backward_patch_edge
    (p : Patch L Ω γ S V α r' d δ M)
    (z : ComplexPlane) (hz : z ∈ closedBox α r' d)
    (w : ℂ) (hw : w ∈ strip r')
    (hnear : ‖w-(z.1+z.2)‖ ≤ 2*δ) :
    (V z.1 z.2,V w z.2) ∈ Ω ∧ ‖L₁₂ L (V z.1 z.2) (V w z.2)‖ ≤ M := by
  have he := p.edge z hz w hw hnear
  exact ⟨he.1, he.2.1⟩

private lemma backward_patch_slice
    (p : Patch L Ω γ S V α r' d δ M)
    (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt V t) (strip r') := by
  intro u hu
  let j : ℂ → ComplexPlane := fun z => (z,t)
  have hmap : Differentiable ℂ j := by
    dsimp [j]
    fun_prop
  have hmap' : AnalyticAt ℂ j u :=
    hmap.differentiableOn.analyticOnNhd isOpen_univ u (mem_univ u)
  have houter : AnalyticAt ℂ (Function.uncurry V) (j u) :=
    p.lift.analytic (u,t) ⟨hu, ht⟩
  exact houter.comp hmap'

theorem backward_remainder (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r' d δ M) (hd : 0 < δ) (hr : r+4*δ ≤ r')
    {y : ℂ} (hy : (y,t) ∈ box α r d 1) (hW : ‖W y t‖ ≤ δ)
    (hu : ‖increment W (y-t) t‖ ≤ δ) :
    ‖(trialStep L V W t).backwardRem y‖ ≤ M^3/δ * ‖increment W (y-t) t‖^2 := by
  change |y.im| + 1 * |t.im| ≤ r ∧ ‖t-(α:ℂ)‖ ≤ d at hy
  obtain ⟨hy, ht⟩ := hy
  rw [one_mul] at hy
  let g := y + W y t
  have hg : |g.im| ≤ |y.im| + δ := by
    dsimp [g]
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl ((Complex.abs_im_le_norm _).trans hW))
  have hg' : g ∈ strip r' := by
    change |g.im| ≤ r'
    linarith [abs_nonneg t.im]
  have hgt : g-t ∈ strip (r+δ) := by
    change |(g-t).im| ≤ r+δ
    rw [sub_eq_add_neg, Complex.add_im, Complex.neg_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have ha := backward_patch_slice p ht
  have hc : ‖deriv (sectionAt V t) g‖ ≤ M :=
    backward_patch_speed p (g,t) ⟨hg',ht⟩
  have hball : ∀ u ∈ Metric.closedBall (g-t) (2*δ),
      AnalyticAt ℂ (sectionAt V t) u ∧ ‖deriv (sectionAt V t) u‖ ≤ M ∧
      (sectionAt V t u,sectionAt V t g) ∈ Ω ∧
      ‖L₁₂ L (sectionAt V t u) (sectionAt V t g)‖ ≤ M := by
    intro u hball
    have hs := phase_closedBall_subset hgt hball
    have hu' : u ∈ strip r' := by
      change |u.im| ≤ r+δ+2*δ at hs
      change |u.im| ≤ r'
      linarith
    have hz : (u,t) ∈ closedBox α r' d := ⟨hu',ht⟩
    have hnear : ‖g-(u+t)‖ ≤ 2*δ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hball
      rw [show g-(u+t) = (g-t)-u by ring, norm_sub_rev]
      exact hball
    exact ⟨ha u hu', backward_patch_speed p (u,t) hz,
      backward_patch_edge p (u,t) hz g hg' hnear⟩
  have hrem := backward_disk_estimate (f := sectionAt V t)
    (c := g) (t := t) (D := increment W (y-t) t) gen hd hu hc hball
  rw [Phase.Step.backwardRem, (trialStep L V W t).D_same rfl]
  exact hrem

end Tilt

end TwistBand
