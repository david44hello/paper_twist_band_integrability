-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem mean_analytic (hr : 0 ≤ r) (hd : d < D) (ha : Joint.Field α r D A) :
    AnalyticOnNhd ℂ (fun t => Phase.phaseMean (sectionAt A t)) (Metric.closedBall (α:ℂ) d) := by
  have heq : Projected.coeffs A 0 = (fun t => Phase.phaseMean (sectionAt A t)) := by
    funext t
    simp [Projected.coeffs, coefficient, wave, Phase.phaseMean, sectionAt]
    rw [div_eq_mul_inv, mul_comm]
  rw [← heq]
  exact Projected.input_analytic hd hr ha 0

end Normalize

end TwistBand
