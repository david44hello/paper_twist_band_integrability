-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
namespace Dyadic

def mesh (n : ℕ) := (1/2:ℝ)^n / 16384
def count (n : ℕ) : ℕ := 4^(n+1)
def controlled (f : ℕ → ℝ) : Prop :=
  ∃ B : ℕ, ∀ n, 0 ≤ f n ∧ f n ≤ cost B n

end Dyadic
end Joint

end TwistBand
