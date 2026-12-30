-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem flat_field (h : Regular α r d 0 W)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt W t) (period:ℂ)) :
    Joint.Field α r d W := by
  have hbox : box α r d 0 = Joint.closedBox α r d := by
    ext z
    simp [box, Joint.closedBox, strip]
  obtain ⟨han, hper, hreal⟩ := h
  rw [hbox] at han hper hreal
  constructor <;> first
    | assumption
    | exact fun t _ => hp t
    | exact fun y t => hp t y

end Tilt

end TwistBand
