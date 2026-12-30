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
theorem mean_conj (hr : 0 ≤ r) (ha : Joint.Field α r d A)
    (ht : ‖t-(α:ℂ)‖ ≤ d) :
    Phase.phaseMean (sectionAt A (conj t)) = conj (Phase.phaseMean (sectionAt A t)) := by
  have hzero (s : ℂ) :
      Projected.coeffs A 0 s = Phase.phaseMean (sectionAt A s) := by
    simp [Projected.coeffs, coefficient, wave, Phase.phaseMean, sectionAt,
      div_eq_mul_inv, mul_comm]
  simpa only [neg_zero, hzero] using Projected.input_symmetry hr ha ht 0

end Normalize

end TwistBand
