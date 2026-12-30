-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open scoped ComplexConjugate
open Division

/-- Bounds in a neighborhood of the original orbit and tangent data. -/
structure Reference (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (γ : ℝ → ℝ → ℝ) (K : Set ℝ) (u : ℝ → ℝ) (α M ρ : ℝ) : Prop where
  size : 1 ≤ M
  slack : 0 < ρ
  disp : ∀ y, |u y - y| + 2 ≤ M
  speed : ∀ y : ℝ, ∀ v : ℂ, ‖v - deriv u y‖ ≤ ρ → GoodValue M⁻¹ M v
  edge : ∀ y : ℝ, ∀ x X : ℂ, ‖x - u y‖ ≤ ρ → ‖X - u (y+α)‖ ≤ ρ →
    Metric.ball (x,X) M⁻¹ ⊆ Ω ∧ ‖L₁₂ L x X‖ ≤ M ∧
    inBand γ K x.re (L₁ L x X).re ∧
    ∀ v w : ℂ, ‖v - deriv u y‖ ≤ ρ → ‖w - deriv u (y+α)‖ ≤ ρ →
      GoodValue M⁻¹ M (v*w*L₁₂ L x X)

def slope (V : Trial) (y t : ℂ) := deriv (sectionAt V t) y

def closedBox (α r d : ℝ) : Set ComplexPlane :=
  {z | |z.1.im| ≤ r ∧ ‖z.2 - (α:ℂ)‖ ≤ d}

structure Shape (α r d : ℝ) (V : Trial) : Prop where
  analytic : AnalyticOnNhd ℂ (Function.uncurry V) (closedBox α r d)
  degree : ∀ z ∈ closedBox α r d, V (z.1+period) z.2 = V z.1 z.2 + period
  real : ∀ z ∈ closedBox α r d, V (conj z.1) (conj z.2) = conj (V z.1 z.2)

def close (u : ℝ → ℝ) (α r d δ : ℝ) (V : Trial) : Prop :=
  ∀ z ∈ closedBox α r d, ‖V z.1 z.2 - u z.1.re‖ ≤ δ ∧
      ‖slope V z.1 z.2 - deriv u z.1.re‖ ≤ δ

def change (α r d e : ℝ) (V W : Trial) : Prop :=
  ∀ z ∈ closedBox α r d, ‖W z.1 z.2 - V z.1 z.2‖ ≤ e ∧
      ‖slope W z.1 z.2 - slope V z.1 z.2‖ ≤ e

/-- A loss of one imaginary shift ensures both neighbors are in the full box. -/
def small (L : ComplexPlane → ℂ) (α r d e : ℝ) (V : Trial) : Prop :=
  ∀ z ∈ closedBox α r d, |z.1.im| + |z.2.im| ≤ r →
    ‖euler L (sectionAt V z.2) z.2 z.1‖ ≤ e

structure Field (α r d : ℝ) (A : Trial) : Prop where
  analytic : AnalyticOnNhd ℂ (Function.uncurry A) (closedBox α r d)
  per : ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ d → Function.Periodic (sectionAt A t) (period:ℂ)
  real : ∀ z ∈ closedBox α r d, A (conj z.1) (conj z.2) = conj (A z.1 z.2)

structure Errors (L : ComplexPlane → ℂ) (α r d s e : ℝ) (V A R : Trial) : Prop where
  lift : Shape α r d V
  flux : Field α r d A
  residue : Field α r d R
  eqn : ∀ z ∈ closedBox α r d, |z.1.im| + |z.2.im| ≤ r →
    euler L (sectionAt V z.2) z.2 z.1 = backward (sectionAt A z.2) z.2 z.1 + R z.1 z.2
  zero : ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ d → MeanZero (sectionAt R t)
  sizeA : ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ d → rowBound 2 (sectionAt A t) r (s^2*e)
  sizeR : ∀ t : ℂ, ‖t - (α:ℂ)‖ ≤ d → rowBound 1 (sectionAt R t) r (s^3*e)

end Joint

end TwistBand
