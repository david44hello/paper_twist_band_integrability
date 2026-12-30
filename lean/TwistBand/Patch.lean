-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.JetLift
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division

/-- Uniform margins inherited from the reference graph. The phase
argument may move twice the size of the buffer in either direction. -/
structure Patch (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (γ : ℝ → ℝ → ℝ) (K : Set ℝ) (V : Trial) (α r d a M : ℝ) : Prop where
  size : 1 ≤ M
  lift : Shape α r d V
  speed : ∀ z ∈ closedBox α r d, GoodValue M⁻¹ M (Joint.slope V z.1 z.2)
  edge : ∀ z ∈ closedBox α r d, ∀ x ∈ strip r, ‖x-(z.1+z.2)‖ ≤ 2*a →
    let p := V z.1 z.2
    let q := V x z.2
    (p,q) ∈ Ω ∧ ‖L₁₂ L p q‖ ≤ M ∧ inBand γ K p.re (L₁ L p q).re ∧
      GoodValue M⁻¹ M (Joint.slope V z.1 z.2 * Joint.slope V x z.2 * L₁₂ L p q)

def coeffAt (L : ComplexPlane → ℂ) (V : Trial) : Trial :=
  fun y t => coeff L (sectionAt V t) t y

def phaseAt (L : ComplexPlane → ℂ) (V A R w : Trial) (t : ℂ) : Phase.Step :=
  ⟨L,t,t,sectionAt V t,sectionAt w t,sectionAt A t,sectionAt R t⟩

def reparam (V w : Trial) : Trial := fun y t => V (y+w y t) t

def increment (w : Trial) : Trial := fun y t => Phase.delta t (sectionAt w t) y

def fluxAt (L : ComplexPlane → ℂ) (V A w : Trial) : Trial :=
  fun y t => A y t + coeffAt L V y t * increment w y t

def transport (L : ComplexPlane → ℂ) (V A w : Trial) : Trial :=
  fun y t => Joint.slope (fun y t => y+w y t) y t *
    (A (y+w y t) t + coeffAt L V (y+w y t) t * increment w y t)

def excess (L : ComplexPlane → ℂ) (V A w : Trial) : Trial :=
  fun y t => transport L V A w y t - fluxAt L V A w y t

def remnant (L : ComplexPlane → ℂ) (V A R w : Trial) : Trial :=
  fun y t => defect L (reparam V w) (transport L V A w) y t - R y t

def finalFlux (L : ComplexPlane → ℂ) (V A w B : Trial) : Trial :=
  fun y t => coeffAt L V y t * (increment w y t - B y t) + excess L V A w y t

end Joint

end TwistBand
