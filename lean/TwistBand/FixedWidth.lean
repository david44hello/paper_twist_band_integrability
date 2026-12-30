-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division

lemma phase_closedBall_subset {r d : ℝ} {z : ℂ}
    (hz : z ∈ strip r) :
    Metric.closedBall z d ⊆ strip (r + d) := by
  intro w hw
  change |z.im| ≤ r at hz
  change |w.im| ≤ r + d
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hi : |w.im - z.im| ≤ d := by
    simpa only [Complex.sub_im] using
      (Complex.abs_im_le_norm (w - z)).trans hw
  rw [abs_le] at hz hi ⊢
  constructor <;> linarith

private lemma phase_strip_convex (r : ℝ) : Convex ℝ (strip r) := by
  intro x hx y hy a b ha hb hab
  change |x.im| ≤ r at hx
  change |y.im| ≤ r at hy
  change |Complex.imCLM (a • x + b • y)| ≤ r
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change |a * x.im + b * y.im| ≤ r
  calc
    |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| :=
      abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

theorem phase_cauchy {f : Fn} {r d B : ℝ} (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (strip (r+d))) (hb : supBound f (r+d) B) :
    supBound (deriv f) r (B/d) := by
  intro z hz
  have hsub : Metric.closedBall z d ⊆ strip (r + d) :=
    phase_closedBall_subset hz
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall z d) := by
    intro w hw
    exact (ha w (hsub hw)).differentiableAt.differentiableWithinAt
  have hcont : DiffContOnCl ℂ f (Metric.ball z d) := by
    refine ⟨hdiff.mono Metric.ball_subset_closedBall,
      hdiff.continuousOn.mono ?_⟩
    exact closure_minimal Metric.ball_subset_closedBall
      Metric.isClosed_closedBall
  have hsphere : ∀ w ∈ Metric.sphere z d, ‖f w‖ ≤ B := by
    intro w hw
    exact hb w (hsub (Metric.sphere_subset_closedBall hw))
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le <;> assumption

theorem phase_change_bound {f : Fn} {r d B : ℝ} (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (strip (r+d))) (hb : supBound f (r+d) B)
    (z w : ℂ) (hz : z ∈ strip r) (hw : w ∈ strip r) :
    ‖f w - f z‖ ≤ B/d * ‖w-z‖ := by
  have hdiff : ∀ u ∈ strip r, DifferentiableAt ℂ f u := by
    intro u hu
    apply (ha u _).differentiableAt
    change |u.im| ≤ r at hu
    change |u.im| ≤ r + d
    exact hu.trans (le_add_of_nonneg_right hd.le)
  have hbound : ∀ u ∈ strip r, ‖deriv f u‖ ≤ B / d :=
    phase_cauchy hd ha hb
  apply (phase_strip_convex r).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound <;> assumption

end TwistBand
