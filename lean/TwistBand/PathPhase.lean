-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Rephase
public import TwistBand.NodeSolution

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
open scoped ComplexConjugate

variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
  {p : Problem} {r b u : ℝ} {W : ℂ → Vec}

theorem phase_laws (h : Paths p Ω r u W) (gen : Generating F U Ω p.L)
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hv' : ∀ z : ℂ, p.V (star z) = star (p.V z))
    (hu : 0 ≤ u) (hb : b < r) :
    AnalyticOnNhd ℂ (correction p W) (strip b) ∧
    (∀ z ∈ strip b, correction p W (z+period) = correction p W z) ∧
    (∀ z ∈ strip b, correction p W (conj z) = conj (correction p W z)) ∧
    supBound (correction p W) b (p.q*u) := by
  have incl : strip b ⊆ openStrip r := fun _ hz => lt_of_le_of_lt hz hb
  obtain ⟨han,hs⟩ := path_bound h hu
  refine ⟨han.mono incl,?_,?_,fun z hz => hs z (incl hz)⟩
  · intro z hz
    unfold correction
    rw [periodic_vector h gen hv (incl hz)]
  · intro z hz
    unfold correction
    rw [paths_conj h gen hv' (incl hz), path_gauge_conj, map_neg]

theorem composed_analytic (h : Paths p Ω r u W) (hu : 0 ≤ u)
    (ha : AnalyticOnNhd ℂ p.V (strip (r+p.q*u))) :
    AnalyticOnNhd ℂ (fun y => p.V (y+correction p W y)) (openStrip r) := by
  obtain ⟨han,hs⟩ := path_bound h hu
  intro y hy
  have hmem : y + correction p W y ∈ strip (r+p.q*u) := by
    change |(y + correction p W y).im| ≤ r+p.q*u
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (le_of_lt hy)
      ((Complex.abs_im_le_norm _).trans (hs y hy)))
  exact AnalyticAt.comp (f:=fun z => z+correction p W z) (ha _ hmem)
    (analyticAt_id.add (han y hy))

theorem within_band {γ : ℝ → ℝ → ℝ} {J : Set ℝ}
    (h : Paths p Ω r u W) (hu : 0 ≤ u)
    (hb : ∀ x : ℝ, ∀ a b : ℂ, ‖a‖ ≤ 2*p.q*u → ‖b‖ ≤ 2*p.q*u →
      inBand γ J (p.V (x+a)).re (L₁ p.L (p.V (x+a)) (p.V (x+p.t+b))).re)
    (x : ℝ) : p.start_in γ J x (W x) := by
  have hx : (x:ℂ) ∈ openStrip r := by simpa [openStrip] using h.hr
  have ho := (gauge_bound h.hq hu (h.good _ hx).2.1).2
  have hzero : p.nodes x (W x) 0 = p.V (x+offset p.q (W x) 0) := by
    unfold Problem.nodes Problem.val Problem.arg Problem.phase offset
    congr 1
    push_cast
    ring
  have hone : p.nodes x (W x) 1 = p.V ((x:ℂ)+p.t+offset p.q (W x) 1) := by
    unfold Problem.nodes Problem.val Problem.arg Problem.phase offset
    congr 1
    push_cast
    ring
  unfold Problem.start_in
  rw [hzero,hone]
  exact hb x _ _ (ho 0 (Nat.zero_le _)) (ho 1 h.hq)

end Node

end TwistBand
