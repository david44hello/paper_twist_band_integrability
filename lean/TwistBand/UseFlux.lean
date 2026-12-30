-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood
public import TwistBand.SlabUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

open Normalize in
theorem final_flux_eq (L : ComplexPlane → ℂ) (V A R w H : Trial)
    (hr : 0 ≤ r) (t : ℂ) :
    EqOn (sectionAt (finalFlux L V A w (Normalize.adjust (cut r (coeffAt L V)) A H)) t)
      ((phaseAt L V A R w t).newA (sectionAt H t)) (strip r) := by
  let p := phaseAt L V A R w t
  have hD : p.D = sectionAt (increment w) t :=
    Phase.Step.D_same p rfl
  have hX : sectionAt (excess L V A w) t = p.X := by
    first
    | apply phase_excess
    | symm
      apply phase_excess
    | funext z
      first
      | apply phase_excess
      | symm
        apply phase_excess
      | unfold Phase.Step.X Phase.Step.J
        rw [hD] <;> rfl
  intro y hy
  have hB : Normalize.adjust (cut r (coeffAt L V)) A H y t =
      p.B (sectionAt H t) y := by
    first
    | apply cut_agreement (w := coeffAt L V) <;> assumption
    | have hcut : EqOn
          (sectionAt (Normalize.adjust (cut r (coeffAt L V)) A H) t)
          (Phase.divisionTarget (sectionAt (coeffAt L V) t)
            (sectionAt A t) (sectionAt H t)) (strip r) := by
        apply cut_agreement (w := coeffAt L V) <;> assumption
      exact hcut hy
    | let c := sectionAt (cut r (coeffAt L V)) t
      have hc : ∀ z ∈ strip r, c z = p.a z := by
        intro z hz
        exact localize_eq (sectionAt (coeffAt L V) t) hz
      have hm : ∀ f : Phase.PhaseFn,
          Phase.phaseMean (f / c) = Phase.phaseMean (f / p.a) := by
        intro f
        unfold Phase.phaseMean
        congr 1
        apply intervalIntegral.integral_congr
        intro x hx
        change f (x : ℂ) / c (x : ℂ) = f (x : ℂ) / p.a (x : ℂ)
        rw [hc _ (by simp [strip, hr])]
      have hconst : Phase.divisionConstant c p.A (sectionAt H t) =
          Phase.divisionConstant p.a p.A (sectionAt H t) := by
        unfold Phase.divisionConstant
        rw [hm, hm]
      change Phase.divisionTarget c p.A (sectionAt H t) y =
        Phase.divisionTarget p.a p.A (sectionAt H t) y
      unfold Phase.divisionTarget Phase.divisionQuotient
      rw [hconst, hc y hy]
  change p.a y * (sectionAt (increment w) t y -
      Normalize.adjust (cut r (coeffAt L V)) A H y t) +
      sectionAt (excess L V A w) t y =
    p.a y * (p.D y - p.B (sectionAt H t) y) + p.X y
  rw [hD, hB, hX]

end Joint

end TwistBand
