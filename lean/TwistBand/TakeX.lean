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
theorem sample_X (gen : Generating F U Ω L)
    (h : Slab.Data (phaseAt L V A R w t) Ω r a s e M k)
    (hr : r < r') (hd : ‖t-(α:ℂ)‖ ≤ d) (hc : Raw α r' d (excess L V A w)) :
    rowBound 2 (sectionAt (cut r' (excess L V A w)) t) r
      (Charges.square (Slab.cost M k s a)*s^2*e^2) := by
  have hf : Field α r d (cut r' (excess L V A w)) := by
    first
    | exact local_field hr hc
    | exact (local_field hr hc).1
  have han := Projected.slice_analytic hf hd
  refine row_two_to_bound (g := (phaseAt L V A R w t).X) han.continuousOn ?_ ?_
  · rw [(phase_excess L V A R w t).1]
    intro y hy
    have hy' : |y.im| < r' := lt_of_le_of_lt (show |y.im| ≤ r from hy) hr
    change localize r' (sectionAt (excess L V A w) t) y =
      sectionAt (excess L V A w) t y
    simp [localize, strip, hy', hy'.le]
  · intro v hv
    exact ((Slab.quadratic h gen).2.2 v hv).1

end Joint

end TwistBand
