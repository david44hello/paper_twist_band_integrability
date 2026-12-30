-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField
public import TwistBand.Prepare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Division Phase

/-- One complex parameter slice. Remember only the spatial margin a,
with the imaginary part of the shift much smaller than the margin. -/
structure Data (p : Phase.Step) (Ω : Set ComplexPlane) (r a s e M k : ℝ) : Prop where
  same : p.b = p.t
  hr : 0 < r
  ha : 0 < a
  hs : 0 < s
  he : 0 < e
  hm : 1 ≤ M
  hk : 1 ≤ k
  ha1 : a ≤ s
  tiny : k*s*e ≤ a/16
  shift : |p.t.im| ≤ a/16
  v : AnalyticOnNhd ℂ p.V (strip (r+8*a))
  bound : supBound (deriv p.V) (r+8*a) M
  edge : ∀ z ∈ strip (r+8*a), ∀ u ∈ strip (r+8*a), ‖u-(z+p.t)‖ ≤ 2*a →
    (p.V z,p.V u) ∈ Ω ∧ ‖L₁₂ p.L (p.V z) (p.V u)‖ ≤ M
  coef : AnalyticOnNhd ℂ p.a (strip (r+6*a)) ∧ supBound p.a (r+6*a) M
  flux : AnalyticOnNhd ℂ p.A (strip (r+6*a)) ∧ Function.Periodic p.A (period:ℂ)
  rest : AnalyticOnNhd ℂ p.R (strip (r+6*a)) ∧ Function.Periodic p.R (period:ℂ)
  sizeA : rowBound 2 p.A (r+6*a) (s^2*e)
  sizeR : rowBound 1 p.R (r+6*a) (s^3*e)
  pair : ∀ z ∈ strip (r+4*a), Phase.euler p.L p.b p.V z = nabla p.b p.A z + p.R z
  w : AnalyticOnNhd ℂ p.w (strip (r+6*a)) ∧ supBound p.w (r+6*a) (k*s*e)
  diff : AnalyticOnNhd ℂ p.D (strip (r+4*a)) ∧ Function.Periodic p.D (period:ℂ)
  sizeD : rowBound 2 p.D (r+4*a) (k*s^2*e)

def cost (M k s a : ℝ) := 100*M^4*k^2*(s/a)

end Slab

end TwistBand
