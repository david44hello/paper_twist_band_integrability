-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SineGrid
public import TwistBand.ConvergentGap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

/-- Integer scale arising from a convergent to α divided by the period. -/
structure Scale (α : ℝ) (Q : ℕ) : Prop where
  pos : 0 < Q
  approx : ∃ p : ℤ, IsCoprime p (Q : ℤ) ∧ |α/period-p/(Q:ℝ)| ≤ 1/(Q:ℝ)^2

def retained (K Q : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ n.natAbs ≤ 2*K*Q

def pole (α d : ℝ) (n : ℤ) : Prop := ∃ i : ℤ, |center n i - α| ≤ d

def delta (n : ℤ) (t : ℂ) := wave n t - 1

def width (Q : ℕ) := 1/(10*(Q:ℝ)^2)

def coord (t : ℂ) (n : ℤ) := max |phase t.re n| |n*t.im|

def cluster (Q : ℕ) (n : ℤ) : ℤ := (4*n)/(Q:ℤ)

end Disk

end TwistBand
