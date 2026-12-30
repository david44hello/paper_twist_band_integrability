-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.Patch
public import TwistBand.TestSample

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Division Projected Testing Disk

/-- Data for the local comparison on a small ordinary disk around a
real rational parameter. R and c are periodic representatives there. -/
structure Point (L : ComplexPlane → ℂ) (V R c G X Y E : Trial) (f : Fn)
    (a r τ x b g : ℝ) : Prop where
  sample : Sample 0 R c G X Y E f a r τ x b g
  field : Joint.Field a r τ R
  eqn : ∀ z ∈ closedBox a r τ, R z.1 z.2 = Jet.E L V z.1 z.2
  coeff : ∀ y ∈ strip r, c y a = coeffAt L V y a

def Tests (L : ComplexPlane → ℂ) (V : Trial) (α r d τ x b g : ℝ) (N : ℕ) :=
  ∀ (q : ℕ) (i : ℤ), 0 < q → q ≤ N → IsCoprime i (q:ℤ) →
    |center q i - α| ≤ d →
      ∃ R c G X Y E f, Point L V R c G X Y E f (center q i) r τ x b g

def rowCharge (N : ℕ) (τ b : ℝ) := (2*N+1:ℝ)*(8*N*b+b/(τ/2))

def testCharge (N : ℕ) (τ δ x b g : ℝ) :=
  2*(2*(x+rowCharge N τ b)+3*Real.exp (-δ*N)*(2*g))

end Tilt

end TwistBand
