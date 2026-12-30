-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem input_analytic {D : ℝ} (hd : d < D) (hr : 0 ≤ r)
    (ha : Joint.Field α r D A) (n : ℤ) :
    AnalyticOnNhd ℂ (coeffs A n) (Metric.closedBall (α:ℂ) d) := by
  have hdiff : DifferentiableOn ℂ (coeffs A n) (Metric.ball (α:ℂ) D) := by
    intro t ht
    have hR : 0 < D - dist t (α:ℂ) :=
      sub_pos.mpr (Metric.mem_ball.mp ht)
    have hg : ∀ a : ℝ, ∀ z ∈ Metric.closedBall t (D - dist t (α:ℂ)),
        AnalyticAt ℂ (Function.uncurry A) ((a:ℂ), z) := by
      intro a z hz
      apply ha.analytic
      change |(a:ℂ).im| ≤ r ∧ ‖z - (α:ℂ)‖ ≤ D
      constructor
      · simpa only [Complex.ofReal_im, abs_zero] using hr
      · rw [← dist_eq_norm]
        exact (dist_triangle z t (α:ℂ)).trans
          (le_sub_iff_add_le.mp (Metric.mem_closedBall.mp hz))
    exact (Jet.coeff_derivative (G := A) (t := t) (n := n) hR hg).differentiableAt.differentiableWithinAt
  intro t ht
  exact (hdiff.analyticOnNhd Metric.isOpen_ball) t
    (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hd))

end Projected

end TwistBand
