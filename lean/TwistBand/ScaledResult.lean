-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StageProof
public import TwistBand.JointReduction
public import TwistBand.CashTotal
public import TwistBand.DyadicTail
public import TwistBand.DyadicMesh
public import TwistBand.DyadicChoose

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open _root_.TwistBand.Joint.Dyadic Charges

theorem scaled_step : CorrectionRule ScaledStep := by
  intro F U D γ c α u Ω L leaf
  obtain ⟨_,S,M,ρ,_,_,hsub,ref,hshift⟩ := start_at_leaf leaf
  filter_upwards [hshift] with δ hδ
  obtain ⟨hd,hρ,_,hu⟩ := hδ
  have hc := total_growth ref.size
  have hd' := scalar (show 0 ≤ 2*δ⁻¹ by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 tail_small
  obtain ⟨B,hB,hcost⟩ := dominate (hc.add hd') N
  refine ⟨B,hB,?_⟩
  intro n hn Q hs
  dsimp only
  intro h1 h2 V A R hv he
  let s := 1/(Q:ℝ)
  have hQ := hs.pos
  have hs0 : 0 < s := by unfold s; positivity
  obtain ⟨hη,hη',hK,hm,hlo,hhi,hw⟩ := mesh_facts n
  obtain ⟨hN',hbd⟩ := hcost n hn
  have ht : total M (mesh n)⁻¹ (count n) ≤ cost B n :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*δ⁻¹)).trans hbd
  obtain ⟨_,hnn⟩ := hc
  have hy : 2*δ⁻¹ ≤ cost B n := (le_add_of_nonneg_left (hnn n).1).trans hbd
  exact one_scaled leaf.generates (fun j hj => leaf.band.leaf j (hsub hj)) ref hd hρ hu hs
    (show s = 1/(Q:ℝ) from rfl) hη hη' (show 0 < tol n by unfold tol; positivity)
    hK hm (hN n hN') (mul_le_mul_of_nonneg_right hlo hs0.le)
    (mul_le_mul_of_nonneg_right hlo (sq_nonneg s)) (mul_le_mul_of_nonneg_right hhi (sq_nonneg s))
    (by rw [← hw]; ring) (by rw [← hw]; ring) ht hy h1 h2 hv he

end Joint

/-- Proposition 4.1. Existence at every prescribed algebraic accuracy
on the scale of a sufficiently large convergent. -/
theorem proposition_4_1 : Proposition41 := Joint.scaled_of_step Joint.scaled_step

theorem chart_of_interior (step : Joint.CorrectionRule Joint.InteriorStep) : Theorem11 :=
  Joint.chart_of_steps Joint.scaled_step step

theorem band_of_interior (step : Joint.CorrectionRule Joint.InteriorStep)
    (chen : ChenRational) : Corollary12 :=
  Joint.band_of_steps Joint.scaled_step step chen

end TwistBand
