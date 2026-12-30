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
theorem slice_analytic (ha : Joint.Field α r d A) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt A t) (strip r) := by
  intro z hz
  change AnalyticAt ℂ (Function.uncurry A ∘ (fun y : ℂ => (y,t))) z
  apply AnalyticAt.comp (f := fun y : ℂ => (y,t))
  · exact ha.analytic (z,t) ⟨hz, ht⟩
  · have hy : AnalyticAt ℂ (fun y : ℂ => y) z := by
      apply analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => t) z := by
      apply analyticAt_const
    first
    | exact hy.prodMk hc
    | exact hy.prod hc
    | fun_prop

end Projected

end TwistBand
