-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Row

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Kernel

/-- The three moments needed in the real estimates of Section 3. -/
structure Moments (K : ℝ → ℝ) : Prop where
  cont : Continuous K
  int0 : MeasureTheory.Integrable K
  int1 : MeasureTheory.Integrable (fun a => K a * a)
  int2 : MeasureTheory.Integrable (fun a => K a * a^2)
  mass : (∫ a, K a) = 1
  first : (∫ a, K a * a) = 0
  second : (∫ a, K a * a^2) = 0

def smooth (K u : ℝ → ℝ) (s y : ℝ) := ∫ a, K a * u (y + s*a)

def tangentError (f : ℝ → ℝ) (x z : ℝ) :=
  f z - f x - deriv f x * (z-x)

def majorant (f : ℝ → ℝ) (x M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ z : ℝ, |deriv f z - deriv f x| ≤ M*|z-x|

def commutator (K u f : ℝ → ℝ) (s y : ℝ) :=
  smooth K (f ∘ u) s y - f (smooth K u s y)

def grad (K u f : ℝ → ℝ) (s y : ℝ) :=
  (∫ a, K a * (deriv u (y+s*a) * deriv f (u (y+s*a)))) -
  deriv f (smooth K u s y) * ∫ a, K a * deriv u (y+s*a)

def mass1 (K : ℝ → ℝ) := ∫ a, |K a * a|
def mass2 (K : ℝ → ℝ) := ∫ a, |K a * a^2|
def mass0 (K : ℝ → ℝ) := ∫ a, |K a|

def boundedSpeed (u : ℝ → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x y, |u x - u y| ≤ L * |x-y|

def slopeControl (u f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ → ℝ, MemLp M 2 (volume.restrict (Icc 0 period)) ∧
    ∀ᵐ y ∂(volume.restrict (Icc 0 period)),
      majorant f (u y) (M y) ∧ DifferentiableAt ℝ (deriv f) (u y)

def realSuccessor (f : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun s => Row.sq (WeightedEuler.δ f (V s) α) / s^4) (𝓝[>] 0) (𝓝 0) ∧
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
    Row.sq (deriv (WeightedEuler.δ f (V s) α)) ≤ B * s^2

end Kernel

end TwistBand
