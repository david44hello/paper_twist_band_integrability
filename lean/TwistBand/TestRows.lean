-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing
public import TwistBand.ProjectResidual

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division

/-- A coefficient comparison at one horizontal height, at one rational
parameter. The data are normalized by the same exponential row weight. -/
structure Row (t : ℂ) (Q K : ℕ) (η x b : ℝ)
    (I : ℤ → ℂ) (H G X Y E : Modes) : Prop where
  eqns : ∀ n ∈ support (K*Q), Equations t n (I n) (H n) (G n) (X n) (Y n) (E n)
  hI : ∀ n ∈ support (K*Q), ‖I n‖ ≤ b
  hY : ∀ n ∈ support (K*Q), ‖Y n t‖ ≤ b
  hY' : ∀ n ∈ support (K*Q), ‖deriv (Y n) t‖ ≤ b / (η/(Q:ℝ)^2)
  hX : ∑ n ∈ support (K*Q), ‖X n t‖^2 ≤ x^2

def compareCost (K Q : ℕ) (η x b : ℝ) :=
  2 * (x + penalty K Q η*b)

def reflectedModes (H : Modes) : Modes := fun n => H (-n)

def reversed (I : ℤ → ℂ) (v : ℝ) : ℤ → ℂ := fun n => I (-n) * weightAt v n

def zeroMeanPart (G : Fn) (y : ℂ) := G y - coefficient (row G 0) 0

end Testing

end TwistBand
