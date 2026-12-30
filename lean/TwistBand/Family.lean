-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Analytic rotation orbits parametrized by the step, with no assumption
that they are leaves of the original foliation. -/
structure Family (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ)
    (T : Set ℝ) (Φ : Plane → Plane) : Prop where
  interval : Interval T
  analytic : AnalyticOnNhd ℝ Φ (cylinder T)
  inside : MapsTo Φ (cylinder T) (Region.bandSet D γ)
  periodic : ∀ t ∈ T, ∀ y : ℝ, Φ (y+period,t) = ((Φ (y,t)).1 + period,(Φ (y,t)).2)
  speed : ∀ t ∈ T, ∀ y, 0 < deriv (chartBase Φ t) y
  dynamics : ∀ t ∈ T, ∀ y, F (Φ (y,t)) = Φ (y+t,t)

def leafThrough (γ : ℝ → ℝ → ℝ) (D : Set ℝ) (p : Plane) :=
  Function.invFunOn (fun c => γ c p.1) D p.2

end TwistBand
