-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Typical

def good (Q : ℕ) (c α : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ z : ℤ,
    c / ((Q:ℝ)*(1+(n:ℝ)/Q)^2) ≤ |(n:ℝ)*α - (z:ℝ)*period|

def bad (n Q : ℕ) (c : ℝ) :=
  {α : ℝ | α ∈ Ico 0 period ∧
    ∃ z : ℤ, |(n:ℝ)*α-z*period| < c / ((Q:ℝ)*(1+(n:ℝ)/Q)^2)}

def fail (Q : ℕ) (c : ℝ) := {α : ℝ | α ∈ Ico 0 period ∧ ¬good Q c α}

def bound (n Q : ℕ) (c : ℝ) := c / ((Q:ℝ)*(1+(n:ℝ)/Q)^2)

end Typical

end TwistBand
