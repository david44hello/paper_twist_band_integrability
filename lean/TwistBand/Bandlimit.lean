-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Kernel Cutoff
open scoped ComplexConjugate

namespace Spectral

def convolve (K : ℝ → ℝ → ℂ) (s : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a : ℝ, K (z.im/s) a * Complex.ofReal (f (z.re+s*a))

/-- Fourier transforms of a compactly supported multiplier times real exponentials.
The parameter w is the imaginary part of the evaluation point in scale units. -/
structure KernelData (χ : ℝ → ℝ) (K : ℝ → ℝ → ℂ) (g : ℝ → ℝ) : Prop where
  moments : Moments g
  axis : ∀ a, K 0 a = Complex.ofReal (g a)
  flat : ∀ t, |t| ≤ 1/2 → χ t = 1
  support : ∀ t, 1 < |t| → χ t = 0
  integrable : ∀ w, MeasureTheory.Integrable (K w)
  transform : ∀ w t : ℝ, (∫ a : ℝ, K w a * wave t a) =
    Complex.ofReal (χ t * Real.exp (-w*t))
  rows : ∃ G : ℝ → ℝ, MeasureTheory.Integrable G ∧
    ∀ w : ℝ, |w| ≤ 32 → ∀ a : ℝ, ‖K w a‖ ≤ G a

def supported (s : ℝ) := Finset.Icc (-⌊s⁻¹⌋) ⌊s⁻¹⌋

def filterPoly (χ : ℝ → ℝ) (s : ℝ) (f : ℝ → ℝ) (z : ℂ) :=
  ∑ n ∈ supported s, coefficient (fun y => Complex.ofReal (f y)) n *
    χ (s*n) * wave n z

def FourierLaw (χ : ℝ → ℝ) (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ f, admissibleInput f → convolve K s f = filterPoly χ s f

end Spectral

end TwistBand
