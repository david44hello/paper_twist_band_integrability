-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FilterLift
public import TwistBand.SlopeControl
public import TwistBand.AverageControl

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Cutoff Kernel

/-- A trigonometric lift of degree at most 1/s with the two successor
estimates of Section 3, for any single irrational graph in the theorem. -/
theorem start_lift {F : Plane → Plane} {U : Set Plane} {γ u : ℝ → ℝ}
    {α : ℝ} (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hi : Irrational (α / period)) (hv : BaseConjugacy (successor F γ) α u) :
    ∃ g V, Moments g ∧ FilterLift g u V ∧
      realSuccessor (successor F γ) (smooth g u) α := by
  have hR := lemma_2_1 F U γ u α tw hu hg hi hv
  obtain ⟨g,V,hg',hV⟩ := filter_construction hR.2.2.1 hv.1
  exact ⟨g,V,hg',hV,successor_of_regular maximal_average_control tw hu hg hi hv hg' hV⟩

end TwistBand
