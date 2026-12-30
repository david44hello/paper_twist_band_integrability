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
theorem raw_remainder (gen : Generating F U Ω L) (hd : 0 < d)
    (ha : 0 < a) (hd' : d ≤ a)
    (h : Shape α (r+4*a) d W) (fit : fits Ω α (r+4*a) d W)
    (hf : Raw α (r+4*a) d A) :
    Raw α (r+2*a) d (defect L W A) := by
  have h43 : r+3*a ≤ r+4*a := by linarith
  have h32 : r+2*a ≤ r+3*a := by linarith
  have hf₃ : Raw α (r+3*a) d A := hf.shrink h43 le_rfl
  have he : Raw α (r+3*a) d (fun y t => euler L (sectionAt W t) t y) := by
    first
    | apply euler_field
    | refine Raw.times (V := fun y t => deriv (sectionAt W t) y) ?_ ?_ <;>
        first | apply slope_field | apply euler_field
    all_goals try apply slope_field
    all_goals try
      first
      | exact gen
      | exact h
      | exact fit
      | exact hd
      | exact ha
      | exact hd'
    all_goals
      first
      | apply h.shrink <;> linarith
      | intro z hz
        exact fit z ⟨le_trans hz.1 (by linarith), hz.2⟩
      | linarith
  have he₂ := he.shrink h32 le_rfl
  unfold defect
  first
  | apply subtract_field
  | refine he₂.minus ?_
    apply subtract_field
  all_goals try
    first
    | exact he
    | exact he₂
    | exact hf₃
    | exact hf
    | exact hd
    | exact ha
    | exact hd'
  all_goals
    first
    | apply he.shrink <;> linarith
    | apply hf.shrink <;> linarith
    | linarith

end Joint

end TwistBand
