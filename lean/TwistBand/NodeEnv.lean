-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeExpansion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem max_envelope {f : Fn} {z : ℂ} (hd : 0 < d)
    (ha : ContinuousOn f (Metric.closedBall z d)) :
    ∃ w ∈ Metric.closedBall z d, ‖RowLoss.envelopeC f d z‖ ≤ ‖f w‖ := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hne : (Metric.closedBall z d).Nonempty :=
    ⟨z, Metric.mem_closedBall_self hd.le⟩
  obtain ⟨w, hw, hmax⟩ :=
    (isCompact_closedBall z d).exists_isMaxOn hne ha.norm
  refine ⟨w, hw, ?_⟩
  let γ : ℝ → ℂ := fun θ => z + (d : ℂ) * Complex.exp (θ * Complex.I)
  have hγ (θ : ℝ) : γ θ ∈ Metric.closedBall z d := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp only [γ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, Complex.norm_exp]
    simp [Complex.mul_re]
  have hcont : Continuous γ := by
    unfold γ
    fun_prop
  have hc : Continuous (fun θ : ℝ => ‖f (γ θ)‖) :=
    (ha.comp_continuous hcont hγ).norm
  have hconst : Continuous (fun _ : ℝ => ‖f w‖) := continuous_const
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..period, ‖f (γ θ)‖ :=
    intervalIntegral.integral_nonneg hp.le (fun θ _ => norm_nonneg _)
  change ‖Complex.ofReal ((∫ θ in (0 : ℝ)..period, ‖f (γ θ)‖) / period)‖ ≤ ‖f w‖
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hnonneg hp.le), div_le_iff₀ hp]
  calc
    (∫ θ in (0 : ℝ)..period, ‖f (γ θ)‖) ≤
        ∫ _θ in (0 : ℝ)..period, ‖f w‖ := by
      apply intervalIntegral.integral_mono_on hp.le
        (hc.intervalIntegrable 0 period) (hconst.intervalIntegrable 0 period)
      intro θ _
      exact hmax (hγ θ)
    _ = ‖f w‖ * period := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

end Node

end TwistBand
