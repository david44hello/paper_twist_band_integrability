-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GridSum
public import TwistBand.GridDist
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

private lemma disk_closedBall_subset {a z : ℂ} {r d : ℝ}
    (hz : z ∈ Metric.closedBall a r) :
    Metric.closedBall z d ⊆ Metric.closedBall a (r+d) := by
  intro w hw
  rw [Metric.mem_closedBall] at hz hw ⊢
  calc
    dist w a ≤ dist w z + dist z a := dist_triangle w z a
    _ ≤ d + r := add_le_add hw hz
    _ = r + d := add_comm d r

private lemma disk_cauchy {f : ℂ → ℂ} {a : ℂ} {r d b : ℝ}
    (hd : 0 < d)
    (ha : AnalyticOnNhd ℂ f (Metric.closedBall a (r+d)))
    (hb : ∀ z ∈ Metric.closedBall a (r+d), ‖f z‖ ≤ b) :
    ∀ z ∈ Metric.closedBall a r, ‖deriv f z‖ ≤ b/d := by
  intro z hz
  have hsub : Metric.closedBall z d ⊆ Metric.closedBall a (r+d) :=
    disk_closedBall_subset hz
  have hf : DifferentiableOn ℂ f (Metric.closedBall z d) := by
    intro w hw
    exact (ha w (hsub hw)).differentiableAt.differentiableWithinAt
  have hc : DiffContOnCl ℂ f (Metric.ball z d) :=
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
  have hs : ∀ w ∈ Metric.sphere z d, ‖f w‖ ≤ b := by
    intro w hw
    exact hb w (hsub (Metric.sphere_subset_closedBall hw))
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le <;> assumption

theorem derivative_disk {f : ℂ → ℂ} {a : ℂ} {r d b : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r)
    (ha : AnalyticOnNhd ℂ f (Metric.closedBall a (r+d)))
    (hb : ∀ z ∈ Metric.closedBall a (r+d), ‖f z‖ ≤ b) :
    (∀ z ∈ Metric.closedBall a r, ‖deriv f z‖ ≤ b/d) ∧
    ∀ z ∈ Metric.closedBall a r, ∀ w ∈ Metric.closedBall a r,
      ‖f z-f w‖ ≤ (b/d) * ‖z-w‖ := by
  have hderiv : ∀ z ∈ Metric.closedBall a r, ‖deriv f z‖ ≤ b/d :=
    disk_cauchy hd ha hb
  refine ⟨hderiv, ?_⟩
  have hdiff : ∀ z ∈ Metric.closedBall a r, DifferentiableAt ℂ f z := by
    intro z hz
    have hz' : z ∈ Metric.closedBall a (r+d) :=
      disk_closedBall_subset hz (Metric.mem_closedBall_self hd.le)
    exact (ha z hz').differentiableAt
  intro z hz w hw
  exact (convex_closedBall a r).norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv hw hz

end Disk

end TwistBand
