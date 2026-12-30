-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Spectral
open Row Cutoff

def row (f : ℂ → ℂ) (v x : ℝ) := f (x + (v : ℂ)*Complex.I)

def shiftLaw (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ r → ∀ n : ℤ, coefficient (row f v) n =
    coefficient (row f 0) n * Real.exp (-(n : ℝ) * v)

def partialPoly (f : ℂ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ supported (s/16), coefficient (row f 0) n * wave n z

def tailBound (f : ℂ → ℂ) (s ε : ℝ) : Prop :=
  ∃ p : ℂ → ℂ, trig s 16 p ∧ (∀ y : ℝ, p y = Complex.ofReal (trace p y)) ∧
    admissibleInput (trace p) ∧ ∀ z ∈ strip s, ‖f z - p z‖ ≤ ε

end Spectral

namespace Cutoff

def fits (Ω : Set ComplexPlane) (V : ℂ → ℂ) (α r : ℝ) : Prop :=
  ∀ z ∈ strip r, (V z,V (z+α)) ∈ Ω

def wide (Ω : Set ComplexPlane) (L : ComplexPlane → ℂ)
    (V : ℝ → ℂ → ℂ) (α : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), fits Ω (V s) α (width s) ∧
    ∀ z ∈ strip (width s), ‖euler L (V s) α z‖ ≤ M / s

def nearAxes (V : ℝ → ℂ → ℂ) (u : ℝ → ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z ∈ strip (r s), ‖V s z - u z.re‖ ≤ ε

end Cutoff

end TwistBand
