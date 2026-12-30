-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Kernel

/-- A pointwise majorant for averages on arbitrary intervals with a prescribed endpoint. -/
def AverageControl : Prop :=
  ∀ g : ℝ → ℝ, MemLp g 2 (volume : Measure ℝ) →
    ∃ M : ℝ → ℝ, MemLp M 2 (volume : Measure ℝ) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ M x ∧ ∀ z : ℝ,
        |∫ t in x..z, g t| ≤ M x * |z-x|

end Kernel

end TwistBand
