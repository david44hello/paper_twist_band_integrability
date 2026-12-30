-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem coeff_bound_one {D : ℝ} (hr : 0 < r) (ha : Joint.Field α r D A)
    (ht : ‖t-(α:ℂ)‖ ≤ D) (hv : |v| ≤ r)
    (h : rowBound 1 (sectionAt A t) r b) (n : ℤ) :
    ‖atHeight v (coeffs A) n t‖ ≤ b := by
  rw [← input_weight hr ha ht hv n]
  refine (complex_coefficient_one (f := sectionAt A t) (v := v) n).trans ?_
  simpa only [pow_one] using h v hv

end Projected

end TwistBand
