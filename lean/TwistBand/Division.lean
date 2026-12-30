-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Division
open Spectral Divisors

def rowBound (p : ℕ) (f : Fn) (r B : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ r → rowPower p f v ≤ B^p

def supBound (f : Fn) (r B : ℝ) : Prop := ∀ z ∈ strip r, ‖f z‖ ≤ B

def symbol (α : ℝ) (n : ℤ) := multiplier α n

def term (α : ℝ) (f : Fn) (n : ℤ) (z : ℂ) :=
  coefficient (row f 0) n / symbol α n * wave n z

def solution (α : ℝ) (f : Fn) (z : ℂ) := ∑' n : ℤ, term α f n z

def sumControl (α : ℝ) (f : Fn) (r : ℝ) : Prop :=
  ∃ b : ℤ → ℝ, Summable b ∧ ∀ n, ∀ z ∈ strip r, ‖term α f n z‖ ≤ b n

def l2control (α : ℝ) (f : Fn) (r B : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ r → ∀ s : Finset ℤ,
    ∑ n ∈ s, ‖coefficient (row f v) n / symbol α n‖^2 ≤ B^2

def l1control (α : ℝ) (f : Fn) (r B : ℝ) : Prop :=
  ∀ z ∈ strip r, ∀ s : Finset ℤ, ∑ n ∈ s, ‖term α f n z‖ ≤ B

def rightInverse (α r d M : ℝ) : Prop :=
  ∀ f : Fn, StripFunction r f → MeanZero f →
    ∃ u : Fn, StripFunction (r-d) u ∧ MeanZero u ∧
      (∀ z ∈ strip (r-d), u (z+α) - u z = f z) ∧
      (∀ B, 0 ≤ B → rowBound 1 f r B → rowBound 2 u (r-d) (M*B)) ∧
      ∀ B, 0 ≤ B → rowBound 2 f r B → supBound u (r-d) (M*B)

end Division

end TwistBand
