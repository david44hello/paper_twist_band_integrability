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
theorem reflected_row (ha : Joint.Field α r d A)
    (ht : ‖t-(α:ℂ)‖ ≤ d) (hv : |v| ≤ r) (m : ℕ) :
    rowPower m (sectionAt (reflection A) t) v =
      rowPower m (sectionAt A t) (-v) := by
  let F : ℝ → ℝ := fun x =>
    ‖sectionAt A t ((x : ℂ) + ((-v : ℝ) : ℂ) * Complex.I)‖ ^ m
  have hflip :
      (fun x : ℝ =>
        ‖sectionAt (reflection A) t ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ m) =
      (fun x : ℝ => F (period - x)) := by
    funext x
    have harg :
        ((period - x : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * Complex.I =
          -((x : ℂ) + (v : ℂ) * Complex.I) + (period : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_neg]
      ring
    change ‖sectionAt A t (-((x : ℂ) + (v : ℂ) * Complex.I))‖ ^ m =
      ‖sectionAt A t (((period - x : ℝ) : ℂ) +
        ((-v : ℝ) : ℂ) * Complex.I)‖ ^ m
    rw [harg, ha.per t ht (-((x : ℂ) + (v : ℂ) * Complex.I))]
  have hint :
      (∫ x in (0 : ℝ)..period, F (period - x)) =
        ∫ x in (0 : ℝ)..period, F x := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  unfold rowPower
  rw [hflip]
  exact congrArg (fun y : ℝ => y / period) hint

end Projected

end TwistBand
