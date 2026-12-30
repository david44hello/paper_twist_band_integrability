-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeTaylorF
public import TwistBand.NodeTaylorB
public import TwistBand.NodeForwardFlux
public import TwistBand.NodeMismatch
public import TwistBand.NodeMass
public import TwistBand.NodeArg

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Division Chain RowLoss

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem}
  {r d M b c u : ℝ} {D : Vec} {y : ℂ}

theorem force_bound (h : Bounds p Ω r d M) (gen : Generating F U Ω p.L)
    (hy : y ∈ strip r) (hu : 0 ≤ u) (hfit : p.q*u ≤ d/4) (hs : size p.q D u)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : size p.q (fun j => envelopeC p.A d (p.phase y j)) b)
    (hr : mass p.q (fun j => p.R (p.arg y D j)) c) :
    mass p.q (p.force y D) (c+4/d*b*u+2*((M+M^3)/d)*u^2) := by
  have hd := h.hd
  have hm := h.hm
  obtain ⟨node,step⟩ := shifted_nodes h hy hu hfit hs
  apply sum_force hb hc hu (by positivity) hd hx hr hs
  intro j hj hj'
  have hk : j-1 < p.q := by omega
  have hprev := node _ hk.le
  have hjm := node _ hj'.le
  obtain ⟨hdp,he,_⟩ := step j hj'
  obtain ⟨hdm,he',_⟩ := step _ hk
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at he'
  have hid := h.pair _ (le_trans hjm (show r+d ≤ r+4*d by linarith))
  have hF := taylor_plus h gen hjm (hdp.trans (by linarith))
  have hB := taylor_minus h gen hjm (hdm.trans (by linarith))
  have hA := miss_A h hy hu hfit hs hj hj' he'
  have hC := miss_a h hy hu hfit hs hj hj' hprev hjm he'
  have hprod : ‖p.mismatch p.a y D j * D (j-1)‖ ≤ M/d * ‖D (j-1)‖^2 := by
    rw [norm_mul,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  rw [p.force_identity hj he he' hid]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) hB).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) hF) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) hprod) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hA) le_rfl) le_rfl) le_rfl).trans ?_
  have hpos : 0 ≤ M/d*‖D j‖^2 := by positivity
  refine le_trans (le_add_of_nonneg_right hpos) ?_
  exact le_of_eq (by ring)

end Node

end TwistBand
