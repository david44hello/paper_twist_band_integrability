-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem analytic_gauge {z : ℂ} {W : ℂ → Vec}
    (hw : ∀ j, AnalyticAt ℂ (fun w => W w j) z) (q : ℕ) :
    AnalyticAt ℂ (fun w => gauge q (W w)) z := by
  have hsum : AnalyticAt ℂ (fun w => total q (integrate (W w))) z := by
    change AnalyticAt ℂ
      (fun w => ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, W w i) z
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro i _
    exact hw i
  have hc : AnalyticAt ℂ (fun _ : ℂ => (q : ℂ)⁻¹) z := analyticAt_const
  simp only [gauge, div_eq_mul_inv]
  exact hsum.mul hc

end Node

end TwistBand
