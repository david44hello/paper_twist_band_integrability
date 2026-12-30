-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectData
public import TwistBand.ProjectFlipBound
public import TwistBand.PoissonTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}
theorem defect_eq (h : DivisionData A H I α d η K Q) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hm : MeanZero (sectionAt A t)) (w : ℝ) :
    Phase.delta t (sectionAt (out w (K*Q) H) t) - sectionAt A t =
      -((sectionAt A t - Poisson.project w (K*Q) (sectionAt A t)) + values w (K*Q) I) := by
  funext y
  change (out w (K*Q) H (y+t) t - out w (K*Q) H y t) - sectionAt A t y =
    -((sectionAt A t y - Poisson.project w (K*Q) (sectionAt A t) y) +
      values w (K*Q) I y)
  rw [division_formula h ht hm w y]
  ring

end Projected

end TwistBand
