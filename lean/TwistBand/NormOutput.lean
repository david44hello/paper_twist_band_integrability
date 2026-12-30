-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NormRegular
public import TwistBand.NormEnergy
public import TwistBand.NormZero

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Projected Joint

/-- Holomorphic balancing, including the estimate on each shifted row.
Only the lower bound on the real part enters the last estimate. -/
theorem normalized {α r d D M : ℝ} {c A H : Trial}
    (hr : 0 < r) (hd : d < D) (hM : 1 ≤ M)
    (hc : Joint.Field α r D c) (hA : Joint.Field α r D A) (hH : Joint.Field α r D H)
    (hh : good α r D M c) :
    Joint.Field α r d (adjust c A H) ∧ vanishes (adjust c A H) α d ∧
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∀ b : ℝ,
      rowBound 2 (sectionAt H t - sectionAt A t) r b →
      rowBound 2 (sectionAt (adjust c A H) t) r (M*b) := by
  have hf := adjust_field hr.le hd hM hc hA hH hh
  have hm : vanishes (adjust c A H) α d := by
    intro t ht
    have ht' := ht.trans hd.le
    have h0 : 0 < M⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hM)
    exact mean_zero hr.le hc hA hH hM hh ht'
      (h0.trans_le (reciprocal_lower hr.le hM hc hh ht'))
  refine ⟨hf,hm,?_⟩
  intro t ht b hb
  have ht' := ht.trans hd.le
  have ha : AnalyticOnNhd ℂ (sectionAt H t - sectionAt A t) (strip r) :=
    fun y hy => (slice_analytic hH ht' y hy).sub (slice_analytic hA ht' y hy)
  refine energy (a:=sectionAt c t) (C:=constant c A H t) hr hM ha (slice_analytic hf ht)
    (hf.per _ ht) (hm _ ht) (fun y hy => (hh (y,t) ⟨hy,ht'⟩).1) ?_ hb
  intro y hy
  have he := equilibrium (A:=A) (H:=H) hM hh (y,t) ⟨hy,ht'⟩
  simp only [Pi.sub_apply,sectionAt]
  change A y t + c y t * adjust c A H y t = H y t + constant c A H t at he
  linear_combination he

end Normalize

end TwistBand
