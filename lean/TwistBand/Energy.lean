-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Energy

def quotient (g : ℝ → ℝ) (h x : ℝ) := (g (x+h) - g x) / h

def bounded (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    (∫ x in (0 : ℝ)..period, (quotient g h x)^2) ≤ C

/-- A normalized secant measured at the base of the chord. -/
def chord (γ V : ℝ → ℝ) (h y : ℝ) :=
  let l := V (y+h) - V y
  (γ (V (y+h)) - γ (V y) - l * deriv γ (V y)) / l^2

def curvature (γ V : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    (∫ y in (0 : ℝ)..period, (chord γ V h y)^2 + (chord γ V (-h) y)^2) ≤ C

end Energy

end TwistBand
