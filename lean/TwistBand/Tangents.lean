-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tangents

def onGraph (γ : ℝ → ℝ) (x : ℝ) : Plane := (x, γ x)

def linearized (F : Plane → Plane) (γ : ℝ → ℝ) (x r : ℝ) : ℕ → Plane
  | 0 => (1,r)
  | n+1 =>
    fderiv ℝ F (onGraph γ ((successor F γ)^[n] x)) (linearized F γ x r n)

def trapped (F : Plane → Plane) (γ : ℝ → ℝ) (m M x r : ℝ) : Prop :=
  ∀ n : ℕ, (linearized F γ x r n).1 ∈ Icc m M

def orbitBounds (f : ℝ → ℝ) (m M : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : ℝ), x ≤ y →
    m*(y-x) ≤ f^[n] y - f^[n] x ∧ f^[n] y - f^[n] x ≤ M*(y-x)

def lip (γ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ x y, |γ x - γ y| ≤ K * |x-y|

def slopes (γ : ℝ → ℝ) (x : ℝ) (h : ℝ) := (γ (x+h) - γ x) / h

end Tangents

end TwistBand
