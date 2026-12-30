-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RealStart
public import TwistBand.PullbackLp

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Cutoff Kernel

theorem transported_bound {u f : ℝ → ℝ} (hu : PositiveSpeed u) (hl : Lift u)
    (hb : BoundedSlopes u) (hf : W22 f) (hfl : Lift f) (hm : AverageControl) :
    slopeControl u f := by
  obtain ⟨M,hM,hP⟩ := bounded_derivative_on_period hl f hf hfl hm
  obtain ⟨h1,h2⟩ := periodic_pullback hl hb hu M
    (fun x => majorant f x (M x) ∧ DifferentiableAt ℝ (deriv f) x) hM hP
  exact ⟨M ∘ u,h1,h2⟩

theorem successor_of_regular {F : Plane → Plane} {U : Set Plane} {γ u K : ℝ → ℝ}
    {V : ℝ → ℂ → ℂ} {α : ℝ} (hm : AverageControl)
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hi : Irrational (α / period)) (hv : BaseConjugacy (successor F γ) α u)
    (hk : Moments K) (hV : FilterLift K u V) :
    realSuccessor (successor F γ) (smooth K u) α := by
  obtain ⟨_,hf,hpos⟩ := lemma_2_1 F U γ u α tw hu hg hi hv
  have hl := (increasing_successor tw hu hg).2.1
  exact filtered_successor hk hpos hv hf.1 hl
    (transported_bound hpos hv.1 hv.2.1 hf hl hm) hV

end TwistBand
