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
theorem final_defect_eq (L : ComplexPlane → ℂ) (V A R w H B : Trial) (t : ℂ)
    (ht : |t.im| ≤ a)
    (he : let p := phaseAt L V A R w t
          EqOn (Phase.euler p.L p.t p.W)
            (Phase.nabla p.t (p.newA (sectionAt H t)) + p.newR (sectionAt H t)) (strip r))
    (hf : EqOn (sectionAt B t) ((phaseAt L V A R w t).newA (sectionAt H t)) (strip (r+a))) :
    EqOn (sectionAt (defect L (reparam V w) B) t)
      ((phaseAt L V A R w t).newR (sectionAt H t)) (strip r) := by
  intro y hy
  have hy0 : |y.im| ≤ r := hy
  have ha : 0 ≤ a := (abs_nonneg _).trans ht
  have hy' : y ∈ strip (r+a) :=
    hy0.trans (le_add_of_nonneg_right ha)
  have hym : y - t ∈ strip (r+a) := by
    change |(y - t).im| ≤ r + a
    rw [Complex.sub_im]
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy0
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
    apply abs_le.mpr
    constructor <;> linarith
  let p := phaseAt L V A R w t
  have hE : Phase.euler p.L p.t p.W y =
      (p.newA (sectionAt H t) y - p.newA (sectionAt H t) (y - t)) +
        p.newR (sectionAt H t) y := he hy
  change Phase.euler p.L p.t p.W y -
      (sectionAt B t y - sectionAt B t (y - t)) =
    p.newR (sectionAt H t) y
  rw [hE, hf hy', hf hym]
  exact add_sub_cancel_left _ _

end Joint

end TwistBand
