-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem reflected_zero (hr : 0 ≤ r) (ha : Joint.Field α r d A)
    (h : vanishes A α d) : vanishes (reflection A) α d := by
  intro u hu
  let f : ℝ → ℂ := fun x => A x u
  change (∫ x in (0 : ℝ)..period, A (-(x : ℂ)) u) = 0
  calc
    _ = ∫ x in (0 : ℝ)..period, f (period - x) := by
      apply intervalIntegral.integral_congr
      intro x _
      change A (-(x : ℂ)) u = A ((period - x : ℝ) : ℂ) u
      rw [Complex.ofReal_sub, sub_eq_add_neg, add_comm (period : ℂ)]
      exact (ha.per u hu (-(x : ℂ))).symm
    _ = ∫ x in (0 : ℝ)..period, f x := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    _ = 0 := h u hu

end Projected

end TwistBand
