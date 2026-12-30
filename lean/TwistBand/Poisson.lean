-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SeriesInversion
public import TwistBand.FourierPoly
public import TwistBand.ShiftLaw
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division

def weight (d : ℝ) (n : ℤ) : ℝ := Real.exp (-d*|(n:ℝ)|)

def kernel (d x : ℝ) : ℂ := ∑' n : ℤ, (weight d n:ℂ) * wave n x

def modulated (d : ℝ) (m : ℤ) (x : ℝ) := wave m x * kernel d x

def conv (g f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ y in (0:ℝ)..period, g y * f (x-y)) / period

def power (p : ℕ) (f : ℝ → ℂ) : ℝ :=
  (∫ x in (0:ℝ)..period, ‖f x‖^p) / period

def low (d : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  1 - Real.exp (-2*d*max ((N:ℝ)-|(n:ℝ)|) 0)

def project (d : ℝ) (N : ℕ) (f : Fn) (y : ℂ) :=
  ∑ n ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (low d N n:ℂ) * coefficient (row f 0) n * wave n y

def remainder (d : ℝ) (N : ℕ) (f : Fn) (v : ℝ) (x : ℝ) : ℂ :=
  (Real.exp (-d*N):ℂ) * conv (modulated d N) (row f (v-d)) x +
  (Real.exp (-d*N):ℂ) * conv (modulated d (-(N:ℤ))) (row f (v+d)) x -
  (Real.exp (-2*d*N):ℂ) * conv (kernel (2*d)) (row f v) x

end Poisson

end TwistBand
