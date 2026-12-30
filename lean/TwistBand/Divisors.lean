-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Divisors
open Spectral

def test (α c τ : ℝ) (Q : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ z : ℤ,
    c / (Q * (1 + (n : ℝ) / Q) ^ τ) ≤ |(n : ℝ)*α - (z : ℝ)*period|

def phase (α : ℝ) (n : ℤ) : ℝ := n * α - (round (n*α / period) : ℤ) * period

def multiplier (α : ℝ) (n : ℤ) : ℂ := wave n α - 1

def weight (α : ℝ) (Q : ℕ) (η : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-2*η*|(n : ℝ)| / Q) / ‖multiplier α n‖^2

def block (Q : ℕ) (n : ℤ) := n.natAbs / Q

def gridBound (α c : ℝ) (B Q : ℕ) : Prop :=
  ∀ k : ℕ, ∀ s : Finset ℤ, (∀ n ∈ s, n ≠ 0 ∧ n.natAbs ≤ (k+1)*Q) →
    (∑ n ∈ s, (‖multiplier α n‖^2)⁻¹) ≤ c*Q^2*((k:ℝ)+1)^B

def weightedBound (α C : ℝ) (B Q : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → Summable (weight α Q η) ∧
    (∑' n : ℤ, weight α Q η n) ≤ C * Q^2 * (η⁻¹)^B

end Divisors

end TwistBand
