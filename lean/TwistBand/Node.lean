-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap
public import TwistBand.Sampling
public import TwistBand.Slab

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division

structure Problem where
  L : ComplexPlane → ℂ
  V : Fn
  A : Fn
  R : Fn
  t : ℝ
  q : ℕ

namespace Problem
variable (p : Problem)

def phase (y : ℂ) (j : ℕ) := y + j*(p.t:ℂ)
def arg (y : ℂ) (D : Vec) (j : ℕ) := p.phase y j + integrate D j
def val (y : ℂ) (D : Vec) (j : ℕ) := p.V (p.arg y D j)
def a : Fn := coeff p.L p.V p.t
def base (y : ℂ) (j : ℕ) := p.a (p.phase y j)

def used (y : ℂ) (D : Vec) (j : ℕ) :=
  p.A (p.arg y D j) + p.a (p.arg y D j)*D j

def flux (y : ℂ) (D : Vec) (j : ℕ) :=
  p.used y D j - p.base y j * D j

def residual (y : ℂ) (D : Vec) (j : ℕ) :=
  deriv p.V (p.arg y D j) *
    (L₁ p.L (p.val y D j) (p.val y D (j+1)) + L₂ p.L (p.val y D (j-1)) (p.val y D j))

def force (y : ℂ) (D : Vec) (j : ℕ) :=
  if j = 0 then 0 else p.residual y D j - (p.used y D j - p.used y D (j-1))

def update (y : ℂ) (D : Vec) : Vec :=
  solve p.q (p.base y) (p.flux y D) (p.force y D)

end Problem

/-- Spatial data at a primitive rational parameter. -/
structure Bounds (p : Problem) (Ω : Set ComplexPlane) (r d M : ℝ) : Prop where
  hr : 0 < r
  hd : 0 < d
  hm : 1 ≤ M
  hq : 0 < p.q
  ht : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i
  grid : d/4 ≤ period/p.q
  lift : AnalyticOnNhd ℂ p.V (strip (r+8*d))
  speed : ∀ y ∈ strip (r+8*d), GoodValue M⁻¹ M (deriv p.V y)
  edge : ∀ z ∈ strip (r+8*d), ∀ u ∈ strip (r+8*d), ‖u-(z+p.t)‖ ≤ 2*d →
    (p.V z,p.V u) ∈ Ω ∧ ‖L₁₂ p.L (p.V z) (p.V u)‖ ≤ M
  coef : AnalyticOnNhd ℂ p.a (strip (r+6*d)) ∧ ∀ y ∈ strip (r+6*d), GoodValue M⁻¹ M (p.a y)
  flux : AnalyticOnNhd ℂ p.A (strip (r+6*d)) ∧ Function.Periodic p.A (period:ℂ)
  rem : AnalyticOnNhd ℂ p.R (strip (r+6*d)) ∧ Function.Periodic p.R (period:ℂ)
  pair : ∀ y ∈ strip (r+4*d), euler p.L p.V p.t y = backward p.A p.t y + p.R y

end Node

end TwistBand
