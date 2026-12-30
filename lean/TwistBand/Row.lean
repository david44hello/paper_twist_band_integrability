-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.WeightedEuler

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Row

open WeightedEuler

def r₁ (L : ComplexPlane → ℂ) (p : Plane) := (L₁ L p.1 p.2).re
def r₂ (L : ComplexPlane → ℂ) (p : Plane) := (L₂ L p.1 p.2).re
def r₁₂ (L : ComplexPlane → ℂ) (p : Plane) := (L₁₂ L p.1 p.2).re
def r₂₂ (L : ComplexPlane → ℂ) (p : Plane) := (deriv (L₂ L p.1) (p.2 : ℂ)).re

def trace (V : ℂ → ℂ) (x : ℝ) := (V x).re

def sq (u : ℝ → ℝ) := ∫ y in (0 : ℝ)..period, (u y)^2
def mass (u : ℝ → ℝ) := ∫ y in (0 : ℝ)..period, |u y|
def flux (L : ComplexPlane → ℂ) (f V : ℝ → ℝ) (α : ℝ) := A₀ (r₁₂ L) f V α
def resid (L : ComplexPlane → ℂ) (f V : ℝ → ℝ) (α : ℝ) :=
  R₀ (r₁ L) (r₂ L) (r₁₂ L) f V α

structure EdgeBounds (L : ComplexPlane → ℂ) (γ f V : ℝ → ℝ) (α B : ℝ) : Prop where
  speed : ∀ t, |deriv V t| ≤ B
  mixed : ∀ t, |r₁₂ L (V t, f (V t))| ≤ B
  second : ∀ t, |r₂₂ L (V t, f (V t)) + deriv γ (f (V t))| ≤ B
  left : ∀ t, |edgeTaylor (r₁ L) (r₁₂ L) f V α t| ≤ B * (δ f V α t)^2
  right : ∀ t, |edgeTaylor (r₂ L) (r₂₂ L) f V α t| ≤ B * (δ f V α t)^2

structure EdgeLaw (L : ComplexPlane → ℂ) (γ f : ℝ → ℝ) : Prop where
  first : ∀ x, r₁ L (x,f x) = γ x
  second : ∀ x, r₂ L (x,f x) = -γ (f x)
  derivative : ∀ x, HasFDerivAt (r₂ L)
    (differential (r₁₂ L (x,f x)) (r₂₂ L (x,f x))) (x,f x)

def smallRealPair (L : ComplexPlane → ℂ) (f : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun s => sq (flux L f (V s) α) / s^4) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun s => mass (resid L f (V s) α) / s^3) (𝓝[>] 0) (𝓝 0)

end Row

end TwistBand
