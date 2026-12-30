-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TangentBounds
public import TwistBand.TangentLimit
public import TwistBand.TangentUnique
public import TwistBand.TangentContinuous
public import TwistBand.TangentDerivative
public import TwistBand.LipGraph
public import TwistBand.GraphSucc
public import TwistBand.SuccessorJet
public import TwistBand.LogSums
public import TwistBand.SpeedTransfer

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Tangents

/-- Every limiting secant is propagated to a vector with uniformly bounded
positive horizontal component. Distinct limiting slopes would then force
unbounded separation of the ratios of two such components by positive twist. -/
theorem graph_C1 {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) : ContDiff ℝ 1 γ := by
  obtain ⟨K,_,hk⟩ := graph_lipschitz tw hu hg hv
  obtain ⟨m,M,hm,_,ho⟩ := iterated_bounds hv
  obtain ⟨δ,hd,hδ⟩ := lower_twist_graph tw hu hg
  have uniq (x r s : ℝ) (hr : trapped F γ m M x r) (hs : trapped F γ m M x s) : r = s :=
    tangent_unique tw hu hm hd hδ hr hs
  have hdif (x : ℝ) := unique_cluster_derivative (γ := γ) (K := K) hk x
    (trapped F γ m M x) (cluster_trapped tw hu hg ho x) (uniq x)
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (hdif x).1.differentiableAt, ?_⟩
  exact unique_trapped_continuous (tangent_closed tw hu hg m M)
    (fun x => (hdif x).2.1) (fun x => (hdif x).2.2) uniq

theorem graph_successor_C1 {F : Plane → Plane} {U : Set Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (tw : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) : PositiveSpeed (successor F γ) := by
  have hc := (slope_chain_estimate (V := V) (graph_C1 tw hu hg hv) tw hu).1
  exact ⟨hc, successor_positive (successor_slopes hv) hc⟩

end TwistBand
