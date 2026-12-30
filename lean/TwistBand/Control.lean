-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.UniformEdges
public import TwistBand.Extension
public import TwistBand.CutoffLiftLaws
public import TwistBand.RealErrors

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Cutoff
open Row WeightedEuler Kernel

def smallErrors (L : ComplexPlane → ℂ) (f : ℝ → ℝ)
    (V : ℝ → ℂ → ℂ) (α : ℝ) : Prop :=
  smallRealPair L f (fun s => trace (V s)) α

def lowTail (E : ℝ → ℂ → ℂ) : Prop :=
  ∃ b : ℝ → ℝ, Tendsto (fun s => b s / s^3) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ b s ∧ Spectral.tailBound (E s) s (b s)

def highStrip (E : ℝ → ℂ → ℂ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    StripFunction (width s) (E s) ∧ ∀ z ∈ strip (width s), ‖E s z‖ ≤ M / s

def stripGeometry (L : ComplexPlane → ℂ) (u : ℝ → ℝ) (V : ℝ → ℂ → ℂ) (α : ℝ) : Prop :=
  ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), GeometryAt L u α b M s (V s)

def boundsOnEdges (L : ComplexPlane → ℂ) (γ f : ℝ → ℝ) (V : ℝ → ℂ → ℂ) (α : ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), EdgeBounds L γ f (trace (V s)) α B

end Cutoff

end TwistBand
