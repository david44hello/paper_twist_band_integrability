-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DivisionInversion
public import TwistBand.DivisionCoefficient
public import TwistBand.TwoDivisions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- An unbounded sequence of admissible scales. The losses for both inverses
are bounded by C times a fixed power of the inverse relative width divided by s. -/
theorem exact_division_scales {α : ℝ} (ha : Admissible α) :
    ∃ C : ℝ, ∃ B : ℕ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ s : ℝ,
      0 < s ∧ s < ε ∧ InversionScale α s C B :=
  scales_for_division coeff_solution invert_rows ha

end TwistBand
