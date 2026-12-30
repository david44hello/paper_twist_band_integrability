-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Division
open scoped ComplexConjugate

structure LiftOn (r : ℝ) (V : Fn) : Prop where
  an : AnalyticOnNhd ℂ V (strip r)
  period_eq : ∀ z : ℂ, V (z+period) = V z + period
  real : ∀ z ∈ strip r, V (conj z) = conj (V z)

def near (u : ℝ → ℝ) (r δ : ℝ) (V : Fn) : Prop :=
  ∀ z ∈ strip r, ‖V z - u z.re‖ ≤ δ ∧
    ‖deriv V z - Complex.ofReal (deriv u z.re)‖ ≤ δ

structure Bounds (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (α r M : ℝ) (V : Fn) : Prop where
  speed : ∀ z ∈ strip r, GoodValue M⁻¹ M (deriv V z)
  coef : ∀ z ∈ strip r, GoodValue M⁻¹ M (coeff L V α z)
  neighbor : ∀ z ∈ strip r, ∀ w ∈ strip r, ‖w - (z+α)‖ ≤ M⁻¹ →
    (V z,V w) ∈ Ω ∧ ‖L₁₂ L (V z) (V w)‖ ≤ M

structure Pair (L : ComplexPlane → ℂ) (α r s e : ℝ) (V A R : Fn) : Prop where
  lift : LiftOn r V
  flux : StripFunction r A
  residue : StripFunction r R
  zero : MeanZero R
  eqn : ∀ z ∈ strip r, euler L V α z = backward A α z + R z
  boundA : rowBound 2 A r (s^2*e)
  boundR : rowBound 1 R r (s^3*e)

def make (L : ComplexPlane → ℂ) (α : ℝ) (V A R w : Fn) : Phase.Step :=
  ⟨L,α,α,V,w,A,R⟩

structure Correction (L : ComplexPlane → ℂ) (α r s e k : ℝ) (V A R w : Fn) : Prop where
  regular : StripFunction r w
  size : supBound w r (k*s*e)
  diff : rowBound 2 (Phase.delta α w) r (k*s^2*e)
  balance : ∀ y ∈ strip r,
    backward (fun x => A x + coeff L V α x * Phase.delta α w x) α y + R y = 0

structure Changes (r s e k : ℝ) (V W : Fn) : Prop where
  value : ∀ z ∈ strip r, ‖W z - V z‖ ≤ k*s*e
  slope : ∀ z ∈ strip r, ‖deriv W z - deriv V z‖ ≤ k*e

end Fixed

end TwistBand
