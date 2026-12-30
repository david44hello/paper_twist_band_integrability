-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathPhase
public import TwistBand.PathDeltaRows
public import TwistBand.PathRealReturn
public import TwistBand.PathNeighbors
public import TwistBand.PathEquationAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
open scoped ComplexConjugate

/-- Exact lift at a primitive rational parameter, with quantitative bounds
in the supremum norm for the correction and the row norm for its increment. -/
theorem rational_phase {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {p : Problem} {r d M E N P ε : ℝ} {γ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (h : BallData p Ω r d M E N P ε)
    (gen : Generating F U Ω p.L) (hr : 2*d < r)
    (leaves : ∀ c ∈ J, InvariantGraph F (γ c))
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hv' : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (hb : ∀ x : ℝ, ∀ a b : ℂ, ‖a‖ ≤ d → ‖b‖ ≤ d →
      inBand γ J (p.V (x+a)).re (L₁ p.L (p.V (x+a)) (p.V (x+p.t+b))).re) :
    let u := radius d P ε
    ∃ w : Fn, AnalyticOnNhd ℂ w (strip (r-2*d)) ∧
      (∀ z ∈ strip (r-2*d), w (z+period) = w z) ∧
      (∀ z ∈ strip (r-2*d), w (conj z) = conj (w z)) ∧
      supBound w (r-2*d) (p.q*u) ∧ rowBound 2 (Phase.delta p.t w) (r-2*d) u ∧
      let V := fun y => p.V (y+w y)
      ∀ y ∈ strip (r-2*d), L₁ p.L (V y) (V (y+p.t)) + L₂ p.L (V (y-p.t)) (V y) = 0 := by
  have hd := h.hd
  have hwide : d < r := by linarith
  have hn : 0 < r-2*d := by linarith
  have sub : r-2*d < r-d := by linarith
  obtain ⟨W,hw⟩ := centered_paths gen h hwide
  let u := radius d P ε
  obtain ⟨_,hu,hfit,_⟩ := h.estimates
  have hu2 : 2*p.q*u ≤ d := by unfold u; linarith
  have hin := within_band hw hu.le
    (fun x a b ha hb' => hb x a b (ha.trans hu2) (hb'.trans hu2))
  obtain ⟨hclose,hrot,hD,hcycle,horb⟩ := rephase hw gen leaves h.ht hv hv' hin
  have hper := fun y hy => periodic_vector hw gen hv (y:=y) hy
  obtain ⟨han,hdeg,hsym,hval⟩ := phase_laws hw gen hv hv' hu.le sub
  have hrow := rows_delta hw hn sub hper hD hcycle
  have hle : r-d+(p.q:ℝ)*u ≤ r+8*d := by linarith
  have hvA := composed_analytic hw hu.le (h.lift.mono (fun _ hy => le_trans hy hle))
  have heA := analytic_eqn gen hvA (fun _ hy => adjacencies hw horb hy)
  have heq := analytic_transfer hw.hr heA (g:=fun _ => 0) (fun _ _ => analyticAt_const)
    (eqn_real hw horb hrot hv hper hclose h.ht)
  exact ⟨correction p W,han,hdeg,hsym,hval,hrow,fun y hy => heq (lt_of_le_of_lt hy sub)⟩

end Node

end TwistBand
