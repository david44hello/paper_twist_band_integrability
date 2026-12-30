-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Identification
public import TwistBand.RealOrbitChart
public import TwistBand.Stationary
public import TwistBand.Band
public import TwistBand.Smoothing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- Real trace of an exact solution on a frequency interval. -/
def StationaryFamily (L : ComplexPlane → ℂ) (Ω : Set ComplexPlane)
    (γ : ℝ → ℝ → ℝ) (D : Set ℝ) (α : ℝ) : Prop :=
  ∃ (T : Set ℝ) (V : Plane → ℝ), Interval T ∧ α ∈ T ∧ AnalyticOnNhd ℝ V (cylinder T) ∧
    (∀ t ∈ T, Lift (fun y => V (y,t))) ∧
    (∀ t ∈ T, ∀ y, 0 < deriv (fun v => V (v,t)) y) ∧
    (∀ t ∈ T, ∀ y, ((V (y,t) : ℂ), (V (y+t,t) : ℂ)) ∈ Ω) ∧
    (∀ t ∈ T, stationary L (fun y => V (y,t)) t) ∧
    ∀ t ∈ T, ∀ y, inBand γ D (V (y,t)) (L₁ L (V (y,t)) (V (y+t,t))).re

/-- Injective analytic maps with positive determinant have analytic inverses
on their images. The open sets here are frequency cylinders. -/
def InverseOnCylinder : Prop :=
  ∀ {T : Set ℝ} {Φ : Plane → Plane}, IsOpen T → AnalyticOnNhd ℝ Φ (cylinder T) →
    (∀ z ∈ cylinder T, 0 < jac Φ z) → InjOn Φ (cylinder T) →
    ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder T) ∧ LeftInvOn Ψ Φ (cylinder T)

theorem exact_to_chart (inverse : InverseOnCylinder) {F : Plane → Plane} {U : Set Plane}
    {D : Set ℝ} {γ : ℝ → ℝ → ℝ} {c α : ℝ} {u : ℝ → ℝ}
    {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane} (tw : Twist F U) (b : Band F U D γ)
    (hc : c ∈ D) (hv : BaseConjugacy (successor F (γ c)) α u)
    (gen : Generating F U Ω L) (hsol : StationaryFamily L Ω γ D α) :
    IntegrableNear F D γ c := by
  obtain ⟨T,V,hT,ht,hA,hD,hS,hP,hE,hB⟩ := hsol
  obtain ⟨Φ,h⟩ := chart_from_orbits gen hT V hA hD hS hP hE hB
  let ρ := Family.label D γ Φ
  obtain ⟨hρ,hM,hγ⟩ := h.label_facts b
  have hin : MapsTo Φ (cylinder T) U := by
    intro p hp
    obtain ⟨z,hz,he⟩ := h.inside hp
    rw [← he]
    exact b.inside z.2 hz z.1
  have act := canonical_of_equivariant tw hT h.analytic hin h.periodic h.dynamics h.speed
  have pos : ∀ z ∈ cylinder T, 0 < jac Φ z := by
    obtain ⟨_,_,_,_,_,_,hJ⟩ := act
    rintro ⟨x,t⟩ ht
    exact (hJ t ht).2 x ▸ (hJ t ht).1
  have hsub : ρ '' T ⊆ D := hM.image_subset
  have hc' : c ∈ ρ '' T := ⟨α,ht,h.identified_center tw b hc ht hv⟩
  have hi := h.label_injective b
  have left := inverse hT.op h.analytic pos (family_injective h)
  refine ⟨ρ '' T,hsub,label_interval hT ρ hρ hi,hc',T,Φ,?_,act⟩
  refine ⟨hT,h.analytic,left,⟨ρ,?_,hγ⟩,?_,?_,h.speed,h.dynamics⟩
  · exact ⟨mapsTo_image _ _,hi,Subset.rfl⟩
  · exact fun t ht => (h.base b t ht).1
  · exact fun t ht => (h.base b t ht).2.2.1

end TwistBand
