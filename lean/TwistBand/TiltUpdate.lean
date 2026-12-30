-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division

def trialStep (L : ComplexPlane → ℂ) (V W : Trial) (t : ℂ) : Phase.Step :=
  phaseAt L V 0 (Jet.E L V) W t

def defectCost (M δ e x a b : ℝ) :=
  2*(a+2*M*b+e/δ*x+4*(M/δ)*x^2+8*(M^3/δ)*x^2)

/-- Conditions for the last change of variables in the interior step.
They make no reference to a central rational or a denominator. -/
structure Update (L : ComplexPlane → ℂ) (V W H B : Trial)
    (α r d δ M e x a b : ℝ) : Prop where
  err : Regular α (r+2*δ) d 1 (Jet.E L V)
  small : bounded α (r+2*δ) d 1 (Jet.E L V) e
  coef : Regular α (r+2*δ) d (1/2) (skew L V)
  size : bounded α (r+2*δ) d (1/2) (skew L V) M
  phase : Joint.Field α (r+2*δ) d W
  change : bounded α (r+2*δ) d 0 W x
  equilibrium : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∃ k : ℂ, ∀ y : ℂ, (y,t) ∈ box α r d (1/2) →
    skew L V y t * B y t = H y t + k
  first : bounded α r d 1 (diff H + Jet.E L V) a
  second : bounded α r d (1/2) (diff W - B) b

end Tilt

end TwistBand
