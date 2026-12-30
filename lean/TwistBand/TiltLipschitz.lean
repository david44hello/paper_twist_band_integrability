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

private lemma motion_patch (p : Patch L Ω γ S V α r d δ M) :
    Shape α r d V ∧
      ∀ z ∈ closedBox α r d, ‖Joint.slope V z.1 z.2‖ ≤ M := by
  exact ⟨p.lift, fun z hz => (p.speed z hz).2.1⟩

private lemma motion_slice
    (ha : AnalyticOnNhd ℂ (Function.uncurry V) (closedBox α r d))
    (ht : ‖t - (α : ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt V t) (strip r) := by
  intro y hy
  let line : ℂ → ComplexPlane := fun z => (z, t)
  have hline : AnalyticAt ℂ line y := by
    unfold line
    first
    | fun_prop
    | exact analyticAt_id.prodMk analyticAt_const
  have hV : AnalyticAt ℂ (Function.uncurry V) (line y) :=
    ha (y, t) ⟨hy, ht⟩
  have hcomp := hV.comp hline
  exact hcomp

private lemma motion_estimate (p : Phase.Step)
    (hd : 0 < δ) (hδ : δ ≤ 1) (hx : 0 ≤ x) (hxδ : x ≤ δ/2)
    (hv : AnalyticOnNhd ℂ p.V (strip (r+2*δ)))
    (hvb : supBound (deriv p.V) (r+2*δ) M)
    (hw : AnalyticOnNhd ℂ p.w (strip (r+2*δ)))
    (hwb : supBound p.w (r+2*δ) x)
    (y : ℂ) (hy : y ∈ strip r) :
    ‖p.W y - p.V y‖ ≤ 2*M/δ*x ∧
      ‖deriv p.W y - deriv p.V y‖ ≤ 2*M/δ*x := by
  rw [show r + 2*δ = r + δ + δ by ring] at hv hvb hw hwb
  have hsub : strip (r+δ) ⊆ strip (r+δ+δ) := by
    intro z hz
    exact (show |z.im| ≤ r+δ from hz).trans (le_add_of_nonneg_right hd.le)
  have hball : Metric.closedBall y δ ⊆ strip (r+δ) :=
    phase_closedBall_subset hy
  have hyball : y ∈ Metric.closedBall y δ :=
    Metric.mem_closedBall_self hd.le
  have hy₁ : y ∈ strip (r+δ) := hball hyball
  have hy₂ : y ∈ strip (r+δ+δ) := hsub hy₁
  have hgy : ‖p.g y - y‖ ≤ x := by
    rw [Phase.Step.g, add_sub_cancel_left]
    exact hwb y hy₂
  have hgball : p.g y ∈ Metric.closedBall y δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hgy.trans (by linarith)
  have hg₁ : p.g y ∈ strip (r+δ) := hball hgball
  have hg₂ : p.g y ∈ strip (r+δ+δ) := hsub hg₁
  have hM : 0 ≤ M := (norm_nonneg _).trans (hvb y hy₂)
  have hwy : DifferentiableAt ℂ p.w y := (hw y hy₂).differentiableAt
  have hvgy : DifferentiableAt ℂ p.V (p.g y) :=
    (hv _ hg₂).differentiableAt
  have hdg : ‖deriv p.g y - 1‖ ≤ x/δ := by
    rw [(p.g_hasDerivAt y hwy).deriv, add_sub_cancel_left]
    exact phase_cauchy hd hw hwb y hy₁
  have hva : AnalyticOnNhd ℂ (deriv p.V) (strip (r+δ+δ)) := by
    intro z hz
    exact (hv z hz).deriv
  have hdv : ‖deriv p.V (p.g y) - deriv p.V y‖ ≤ M/δ*x := by
    exact (phase_change_bound hd hva hvb y (p.g y) hy₁ hg₁).trans
      (mul_le_mul_of_nonneg_left hgy (div_nonneg hM hd.le))
  constructor
  · have hdV : ∀ z ∈ Metric.closedBall y δ, DifferentiableAt ℂ p.V z := by
      intro z hz
      exact (hv z (hsub (hball hz))).differentiableAt
    have hbV : ∀ z ∈ Metric.closedBall y δ, ‖deriv p.V z‖ ≤ M := by
      intro z hz
      exact hvb z (hsub (hball hz))
    have hval : ‖p.V (p.g y) - p.V y‖ ≤ M * ‖p.g y - y‖ := by
      exact (convex_closedBall y δ).norm_image_sub_le_of_norm_deriv_le
        hdV hbV hyball hgball
    have hcost : M ≤ 2*M/δ := by
      apply (le_div_iff₀ hd).2
      exact (mul_le_mul_of_nonneg_left hδ hM).trans (by linarith)
    exact hval.trans ((mul_le_mul_of_nonneg_left hgy hM).trans
      (mul_le_mul_of_nonneg_right hcost hx))
  · rw [p.W_deriv y hvgy hwy]
    calc
      _ = ‖deriv p.V (p.g y) * (deriv p.g y - 1) +
            (deriv p.V (p.g y) - deriv p.V y)‖ := by
              congr 1
              ring
      _ ≤ M * (x/δ) + M/δ*x := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hdv)
        rw [norm_mul]
        exact mul_le_mul (hvb _ hg₂) hdg (norm_nonneg _) hM
      _ = 2*M/δ*x := by ring

theorem lift_motion (p : Patch L Ω γ S V α r' d δ M) (hr : r+4*δ ≤ r')
    (hd : 0 < δ) (hδ : δ ≤ 1) (hx : 0 ≤ x) (hxδ : x ≤ δ/2)
    (hw : Joint.Field α (r+2*δ) d W) (hb : bounded α (r+2*δ) d 0 W x) :
    Shape α r d (reparam V W) ∧ change α r d (2*M/δ*x) V (reparam V W) := by
  have hr₂ : r + 2*δ ≤ r' := by linarith
  have hr₀ : r ≤ r + 2*δ := by linarith
  obtain ⟨hV, hs⟩ := motion_patch (p.shrink hr₂ le_rfl)
  have hbound : ∀ z ∈ closedBox α (r+2*δ) d, ‖W z.1 z.2‖ ≤ x := by
    intro z hz
    refine hb z ⟨?_, hz.2⟩
    rw [zero_mul, add_zero]
    exact hz.1
  have hsmall : ∀ z ∈ closedBox α r d, ‖W z.1 z.2‖ ≤ x := by
    intro z hz
    exact hbound z ⟨le_trans hz.1 hr₀, hz.2⟩
  constructor
  · exact (field_compose hV (hw.shrink hr₀ le_rfl) hsmall (by linarith)).1
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hvt : AnalyticOnNhd ℂ (sectionAt V t) (strip (r+2*δ)) :=
      motion_slice hV.analytic ht
    have hwt : AnalyticOnNhd ℂ (sectionAt W t) (strip (r+2*δ)) :=
      motion_slice hw.analytic ht
    have hvb : supBound (deriv (sectionAt V t)) (r+2*δ) M := by
      intro z hz
      exact hs (z, t) ⟨hz, ht⟩
    have hwb : supBound (sectionAt W t) (r+2*δ) x := by
      intro z hz
      exact hbound (z, t) ⟨hz, ht⟩
    exact motion_estimate (r := r) (M := M) (trialStep L V W t)
      hd hδ hx hxδ hvt hvb hwt hwb y hy

end Tilt

end TwistBand
