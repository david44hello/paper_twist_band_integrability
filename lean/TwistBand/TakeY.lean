-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchAlgebra
public import TwistBand.Charges
public import TwistBand.SlabUpdate
public import TwistBand.MoveMultiply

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
theorem sample_Y (gen : Generating F U Ω L)
    (h : Slab.Data (phaseAt L V A R w t) Ω r a s e M k)
    (hr : r < r') (hd : ‖t-(α:ℂ)‖ ≤ d) (hc : Raw α r' d (remnant L V A R w)) :
    rowBound 1 (sectionAt (cut r' (remnant L V A R w)) t) r
      (Charges.cubic (Slab.cost M k s a)*s^3*e^2) := by
  obtain ⟨hf, hagree⟩ := local_field hr hc
  have ha := Projected.slice_analytic hf hd
  have hcut : EqOn (sectionAt (cut r' (remnant L V A R w)) t)
      (sectionAt (remnant L V A R w) t) (strip r) := by
    intro y hy
    have hy' : |y.im| ≤ r' := le_trans (show |y.im| ≤ r from hy) hr.le
    have hbox : (y,t) ∈ closedBox α r' d := by
      constructor <;> first | exact hy' | exact hd
    exact hagree (y,t) hbox
  have hq := Slab.quadratic h gen
  have hY := phase_remnant (r := r) L V A R w t hq.1
  refine row_one_to_bound ha.continuousOn (hcut.trans hY.symm) ?_
  intro v hv
  exact (hq.2.2 v hv).2

end Joint

end TwistBand
