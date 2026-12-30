-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Node

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem analytic_nodes {z : ℂ} {Y : ℂ → ℂ} {W : ℂ → Vec}
    (hY : AnalyticAt ℂ Y z) (hw : ∀ j, AnalyticAt ℂ (fun w => W w j) z)
    (p : Problem) (j : ℕ) : AnalyticAt ℂ (fun w => p.arg (Y w) (W w) j) z := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (j : ℂ) * (p.t : ℂ)) z :=
    analyticAt_const
  have hs : AnalyticAt ℂ (fun w => ∑ i ∈ Finset.range j, W w i) z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact hw i
  unfold Problem.arg Problem.phase Chain.integrate
  exact (hY.add hc).add hs

end Node

end TwistBand
