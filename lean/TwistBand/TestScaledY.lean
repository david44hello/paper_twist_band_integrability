-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem differentiated_bound (hQ : 0 < Q) (hη : 0 < η) {a : ℝ}
    {Y : Trial} {r d : ℝ} (hr : 0 < r) (hd : η/(Q:ℝ)^2 < d)
    (hy : Joint.Field a r d Y) {v : ℝ} (hv : |v| ≤ r)
    (hb : ∀ t : ℂ, ‖t-(a:ℂ)‖ ≤ d → rowBound 1 (Joint.sectionAt Y t) r b) (n : ℤ) :
    ‖deriv (atHeight v (coeffs Y) n) (a:ℂ)‖ ≤ b / (η/(Q:ℝ)^2) := by
  have hδ : 0 < η / (Q : ℝ)^2 := by positivity
  have hdiff : DifferentiableOn ℂ (atHeight v (coeffs Y) n)
      (Metric.ball (a : ℂ) d) := by
    intro z hz
    have hrad := sub_pos.mpr (Metric.mem_ball.mp hz)
    have hc : DifferentiableAt ℂ (coeffs Y n) z := by
      refine (Jet.coeff_derivative (G := Y) (n := n) (t := z) hrad ?_).differentiableAt
      intro x w hw
      refine hy.analytic ((x : ℂ), w) ⟨?_, ?_⟩
      · change |(x : ℂ).im| ≤ r
        simpa only [Complex.ofReal_im, abs_zero] using hr.le
      · change ‖w - (a : ℂ)‖ ≤ d
        rw [← dist_eq_norm]
        exact (dist_triangle w z (a : ℂ)).trans
          (le_sub_iff_add_le.mp (Metric.mem_closedBall.mp hw))
    exact (hc.mul_const (weightAt v n)).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (atHeight v (coeffs Y) n)
      (Metric.closedBall (a : ℂ) (0 + η / (Q : ℝ)^2)) := by
    rw [zero_add]
    intro z hz
    exact hdiff.analyticOnNhd Metric.isOpen_ball z
      (Metric.closedBall_subset_ball hd hz)
  have hbound : ∀ z ∈ Metric.closedBall (a : ℂ) (0 + η / (Q : ℝ)^2),
      ‖atHeight v (coeffs Y) n z‖ ≤ b := by
    rw [zero_add]
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz' : ‖z - (a : ℂ)‖ ≤ d := hz.trans hd.le
    rw [← input_weight hr hy hz' hv n]
    refine (complex_coefficient_one (f := Joint.sectionAt Y z) (v := v) n).trans ?_
    simpa only [pow_one] using hb z hz' v hv
  exact (Disk.derivative_disk hδ (le_refl (0 : ℝ)) han hbound).1
    (a : ℂ) (Metric.mem_closedBall_self (le_refl _))

end Testing

end TwistBand
