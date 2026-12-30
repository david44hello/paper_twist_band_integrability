-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division

private lemma remainder_second_deriv {f : ℂ → ℂ} {z x : ℂ} {d M : ℝ}
    (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (Metric.closedBall z (2*d)))
    (hb : ∀ y ∈ Metric.closedBall z (2*d), ‖deriv f y‖ ≤ M)
    (hx : x ∈ Metric.closedBall z d) :
    ‖deriv (deriv f) x‖ ≤ M / d := by
  have hsub : Metric.closedBall x d ⊆ Metric.closedBall z (2*d) := by
    intro y hy
    apply Metric.mem_closedBall.mpr
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ ≤ d + d := add_le_add (Metric.mem_closedBall.mp hy)
        (Metric.mem_closedBall.mp hx)
      _ = 2*d := (two_mul d).symm
  have hdiff : DifferentiableOn ℂ (deriv f) (Metric.closedBall x d) := by
    intro y hy
    exact (ha y (hsub hy)).deriv.differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (deriv f) (Metric.ball x d) := by
    refine ⟨hdiff.mono Metric.ball_subset_closedBall,
      hdiff.continuousOn.mono ?_⟩
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hsphere : ∀ y ∈ Metric.sphere x d, ‖deriv f y‖ ≤ M := by
    intro y hy
    exact hb y (hsub (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hy).le))
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le <;> assumption

private lemma remainder_disk_mvt {g : ℂ → ℂ} {z y : ℂ} {r C : ℝ}
    (hg : ∀ x ∈ Metric.closedBall z r, DifferentiableAt ℂ g x)
    (hb : ∀ x ∈ Metric.closedBall z r, ‖deriv g x‖ ≤ C)
    (hz : z ∈ Metric.closedBall z r)
    (hy : y ∈ Metric.closedBall z r) :
    ‖g y - g z‖ ≤ C * ‖y-z‖ := by
  have hc : Convex ℝ (Metric.closedBall z r) := convex_closedBall z r
  apply hc.norm_image_sub_le_of_norm_deriv_le hg hb <;> assumption

theorem disk_remainder {f : ℂ → ℂ} {z w : ℂ} {d M : ℝ} (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (Metric.closedBall z (2*d)))
    (hb : ∀ x ∈ Metric.closedBall z (2*d), ‖deriv f x‖ ≤ M)
    (hw : ‖w‖ ≤ d) :
    ‖f (z+w) - f z - deriv f z * w‖ ≤ M/d * ‖w‖^2 := by
  have hz : z ∈ Metric.closedBall z ‖w‖ :=
    Metric.mem_closedBall_self (norm_nonneg w)
  have hzw : z + w ∈ Metric.closedBall z ‖w‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hsub : Metric.closedBall z ‖w‖ ⊆ Metric.closedBall z d :=
    Metric.closedBall_subset_closedBall hw
  have hsub' : Metric.closedBall z ‖w‖ ⊆ Metric.closedBall z (2*d) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hM : 0 ≤ M :=
    (norm_nonneg (deriv f z)).trans (hb z (hsub' hz))
  have hf : ∀ x ∈ Metric.closedBall z ‖w‖, DifferentiableAt ℂ f x := by
    intro x hx
    exact (ha x (hsub' hx)).differentiableAt
  have hdf : ∀ x ∈ Metric.closedBall z ‖w‖,
      DifferentiableAt ℂ (deriv f) x := by
    intro x hx
    exact (ha x (hsub' hx)).deriv.differentiableAt
  have hdd : ∀ x ∈ Metric.closedBall z ‖w‖,
      ‖deriv (deriv f) x‖ ≤ M / d := by
    intro x hx
    exact remainder_second_deriv hd ha hb (hsub hx)
  have hslope : ∀ x ∈ Metric.closedBall z ‖w‖,
      ‖deriv f x - deriv f z‖ ≤ M / d * ‖w‖ := by
    intro x hx
    calc
      ‖deriv f x - deriv f z‖ ≤ M / d * ‖x-z‖ :=
        remainder_disk_mvt hdf hdd hz hx
      _ ≤ M / d * ‖w‖ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hM hd.le)
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.mp hx
  let g : ℂ → ℂ := fun x => f x - deriv f z * (x-z)
  have hg : ∀ x ∈ Metric.closedBall z ‖w‖,
      HasDerivAt g (deriv f x - deriv f z) x := by
    intro x hx
    have h := (hf x hx).hasDerivAt.sub
      (((hasDerivAt_id x).sub_const z).const_mul (deriv f z))
    simp only [id, mul_one] at h
    exact h
  have hgd : ∀ x ∈ Metric.closedBall z ‖w‖,
      DifferentiableAt ℂ g x := by
    intro x hx
    exact (hg x hx).differentiableAt
  have hgb : ∀ x ∈ Metric.closedBall z ‖w‖,
      ‖deriv g x‖ ≤ M / d * ‖w‖ := by
    intro x hx
    rw [(hg x hx).deriv]
    exact hslope x hx
  have h := remainder_disk_mvt hgd hgb hz hzw
  calc
    ‖f (z+w) - f z - deriv f z * w‖ = ‖g (z+w) - g z‖ := by
      dsimp [g]
      congr 1
      ring
    _ ≤ M / d * ‖w‖ * ‖z+w-z‖ := h
    _ = M/d * ‖w‖^2 := by
      rw [add_sub_cancel_left, pow_two, mul_assoc]

end TwistBand
