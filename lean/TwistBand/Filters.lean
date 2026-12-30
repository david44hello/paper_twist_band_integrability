-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Cutoff
open scoped ComplexConjugate
open Row Kernel

def width (s : ℝ) := s * Real.log (1 / s) / 2

def admissibleInput (f : ℝ → ℝ) := Continuous f ∧ Function.Periodic f period

def traceMean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..period, f x) / period
def center (f : ℝ → ℝ) (x : ℝ) := f x - traceMean f

def trig (s L : ℝ) (p : ℂ → ℂ) : Prop :=
  ∃ (S : Finset ℤ) (a : ℤ → ℂ), (∀ n ∈ S, |(n : ℝ)| * s ≤ L) ∧
    ∀ y : ℂ, p y = ∑ n ∈ S, a n * Complex.exp (Complex.I * n * y)

def bwd (f : ℝ → ℝ) (α y : ℝ) := f y - f (y-α)

/-- Stable Fourier cutoff with a flat passband. All functions in the bounds
are real continuous periodic inputs, the outputs are holomorphic. -/
structure Projector (s C : ℝ) (S : (ℝ → ℝ) → ℂ → ℂ) : Prop where
  stripFn : ∀ f, admissibleInput f → StripFunction s (S f)
  add : ∀ f g, admissibleInput f → admissibleInput g →
    S (fun y => f y + g y) = fun y => S f y + S g y
  diff : ∀ f, admissibleInput f → ∀ α : ℝ, S (bwd f α) = backward (S f) α
  mean : ∀ f, admissibleInput f → (∫ x in (0:ℝ)..period, S f x) =
    Complex.ofReal (∫ x in (0:ℝ)..period, f x)
  sqBound : ∀ f, admissibleInput f → ∀ v, |v| ≤ s →
    rowPower 2 (S f) v ≤ C * Row.sq f
  absBound : ∀ f, admissibleInput f → ∀ v, |v| ≤ s →
    rowPower 1 (S f) v ≤ C * mass f
  supBound : ∀ f, admissibleInput f → ∀ R : ℝ, (∀ x, |f x| ≤ R) →
    ∀ z ∈ strip s, ‖S f z‖ ≤ C * R
  pass : ∀ p, trig s 16 p → (∀ y : ℝ, p y = (trace p y : ℂ)) → S (trace p) = p

structure FilterLift (K u : ℝ → ℝ) (V : ℝ → ℂ → ℂ) : Prop where
  cutoff : ∀ s, 0 < s → CutoffLift s (V s)
  axis : ∀ s, 0 < s → trace (V s) = smooth K u s
  derivative : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ z ∈ strip s, ‖deriv (V s) z - Complex.ofReal (deriv u z.re)‖ ≤ ε

/-- A complex lift on the phase strip, with the two derivative estimates used
in the weighted Euler equation. -/
structure GeometryAt (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (α b M s : ℝ) (V : ℂ → ℂ) : Prop where
  cutoff : CutoffLift s V
  near : ∀ z ∈ strip s, ‖V z - (u z.re : ℂ)‖ ≤ M*s
  good : ∀ z ∈ strip s, GoodValue b M (deriv V z) ∧ GoodValue b M (coeff L V α z)
  zero : MeanZero (euler L V α)

end Cutoff

end TwistBand
