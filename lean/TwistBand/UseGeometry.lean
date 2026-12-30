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
theorem analytic_weight (gen : Generating F U Ω L)
    (p : Patch L Ω γ K V α r' d a M) (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r+d < r') :
    Raw α r d (coeffAt L V) ∧ Normalize.good α r d M (coeffAt L V) := by
  obtain ⟨hfit, hgood⟩ := coeff_good p ha hd hr.le
  refine ⟨?_, hgood⟩
  have hv : Shape α (r+d) d V := p.lift.shrink hr.le le_rfl
  have hs : Raw α (r+d) d (slope V) := slope_field hr p.lift
  have hrd : r ≤ r+d := le_add_of_nonneg_right hd
  unfold coeffAt
  apply coeff_raw gen
  all_goals
    first
    | exact hv
    | exact hs
    | exact hfit
    | exact hd
    | exact le_rfl
    | exact hrd
    | exact hv.shrink hrd le_rfl
    | exact hs.shrink hrd le_rfl
    | exact hr
    | exact hr.le
    | exact p.lift

end Joint

end TwistBand
