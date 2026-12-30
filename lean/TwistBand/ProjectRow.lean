-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem input_weight {D : ℝ} (hr : 0 < r) (ha : Joint.Field α r D A)
    (ht : ‖t-(α:ℂ)‖ ≤ D) (hv : |v| ≤ r) (n : ℤ) :
    coefficient (row (sectionAt A t) v) n = atHeight v (coeffs A) n t := by
  have han : AnalyticOnNhd ℂ (sectionAt A t) (strip r) := by
    intro z hz
    have hs : AnalyticAt ℂ (fun y : ℂ => (y, t)) z := by
      first
      | exact analyticAt_id.prodMk analyticAt_const
      | exact analyticAt_id.prod analyticAt_const
      | fun_prop
    exact AnalyticAt.comp (f := fun y : ℂ => (y, t))
      (ha.analytic (z, t) ⟨hz, ht⟩) hs
  have hzero : row (sectionAt A t) 0 = fun x : ℝ => A x t := by
    funext x
    simp [row, sectionAt]
  simpa only [hzero, atHeight, coeffs, weightAt] using
    (coefficient_shift_complex hr (f := sectionAt A t)
      ⟨han, ha.per t ht⟩ v hv n)

end Projected

end TwistBand
