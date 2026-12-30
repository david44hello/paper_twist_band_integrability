-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Slab
public import TwistBand.StartChanges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Phase Division RowLoss
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Phase.Step} {r a s e M k v : ℝ}
theorem dg (h : Data p Ω r a s e M k) (y : ℂ) (hy : y ∈ strip r) :
    ‖deriv p.g y‖ ≤ 2 ∧ ‖deriv p.g y-1‖ ≤ (k*s/a)*e := by
  have hsub : strip (r+a) ⊆ strip (r+6*a) := by
    intro z hz
    change |z.im| ≤ r+a at hz
    change |z.im| ≤ r+6*a
    linarith only [hz, h.ha]
  have hy' : y ∈ strip (r+a) := by
    change |y.im| ≤ r at hy
    change |y.im| ≤ r+a
    exact hy.trans (le_add_of_nonneg_right h.ha.le)
  have hw : ‖deriv p.w y‖ ≤ k*s*e/a :=
    phase_cauchy (f := p.w) (r := r) (B := k*s*e) h.ha
      (fun z hz => h.w.1 z (hsub hz))
      (fun z hz => h.w.2 z (hsub hz)) y hy
  have hsmall : k*s*e/a ≤ 1 := by
    apply (div_le_iff₀ h.ha).2
    linarith only [h.tiny, h.ha]
  have hd := (p.g_hasDerivAt y (h.w.1 y (hsub hy')).differentiableAt).deriv
  rw [hd, add_sub_cancel_left]
  constructor
  · calc
      ‖(1 : ℂ) + deriv p.w y‖ ≤ ‖(1 : ℂ)‖ + ‖deriv p.w y‖ :=
        norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith only [hw, hsmall]
  · calc
      ‖deriv p.w y‖ ≤ k*s*e/a := hw
      _ = (k*s/a)*e := by ring

end Slab

end TwistBand
