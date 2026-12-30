-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open scoped FourierTransform
namespace Spectral

structure Symbol (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  even : Function.Even χ
  flat : ∀ t, |t| ≤ 1/2 → χ t = 1
  support : ∀ t, 1 < |t| → χ t = 0

def symbolAt (χ : ℝ → ℝ) (w ξ : ℝ) : ℂ :=
  Complex.ofReal (χ (-period * ξ) * Real.exp (w * period * ξ))

def rowKernel (χ : ℝ → ℝ) (w : ℝ) : ℝ → ℂ := 𝓕⁻ (symbolAt χ w)

def realKernel (χ : ℝ → ℝ) (a : ℝ) := (rowKernel χ 0 a).re

end Spectral

end TwistBand
