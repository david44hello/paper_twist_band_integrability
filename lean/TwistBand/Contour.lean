-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Contour
open Metric Real
open scoped ComplexConjugate

abbrev Rim (a : ℂ) (r : ℝ) := ↥(sphere a r)
abbrev RimPair (a b : ℂ) (r : ℝ) := Rim a r × Rim b r

def integralLaw (a : ℂ) (r : ℝ) (D : C(Rim a r, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ f : ℂ → ℂ, ContinuousOn f (sphere a r) → ∀ g : C(Rim a r, ℂ),
    (∀ p, g p = f p.val) → D g = (2*π*Complex.I : ℂ)⁻¹ * (∮ z in C(a,r), f z)

def doubleLaw (a b : ℂ) (r : ℝ) (T : C(RimPair a b r, ℂ) →L[ℂ] ℂ)
    (A : C(Rim a r, ℂ) →L[ℂ] ℂ) (B : C(Rim b r, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ (g : C(RimPair a b r, ℂ)) (h : C(Rim a r, ℂ)),
   (∀ p, h p = B ⟨fun q => g (p,q), by fun_prop⟩) → T g = A h

def evaluation (a b : ℂ) (r : ℝ) (T : C(RimPair a b r, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ (F : ComplexPlane → ℂ), AnalyticOnNhd ℂ F (closedBall (a,b) r) →
    ∀ z ∈ ball (a,b) r, ∀ g : C(RimPair a b r, ℂ),
      (∀ p, g p = (p.1.val-z.1)⁻¹ * (p.2.val-z.2)⁻¹ * F (p.1.val,p.2.val)) →
      T g = F z

end Contour

end TwistBand
