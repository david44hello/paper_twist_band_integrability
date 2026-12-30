-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem positive_costs (hM : 1 ≤ M) (hP : 2 ≤ P) (p : ℕ) :
    1 ≤ point M P ∧ 1 ≤ step M P ∧ 0 < second M P ∧ 0 < third M P ∧
    0 < flux M P ∧ 0 < one p M P ∧ 0 < mid M (one p M P) ∧
    0 < compare M P (one p M P) ∧ 0 < two p M P ∧ 0 < error M P (one p M P) (two p M P) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hP0 : 0 < P := by linarith only [hP]
  have hS : 1 ≤ 10000*P^2 := by
    linarith only [hP, sq_nonneg (P - 2)]
  have hpoint : 1 ≤ point M P := by
    unfold point
    exact (Node.choose_nodes hM (show (1 : ℝ) ≤ 2 by norm_num) hS).1
  have hstep : 1 ≤ step M P := by
    unfold step
    linarith only [hpoint]
  have hstep0 : 0 < step M P := lt_of_lt_of_le zero_lt_one hstep
  have hphase : 0 < phase M P := by
    unfold phase
    positivity
  have hsecond : 0 < second M P := by
    unfold second Charges.square
    positivity
  have hthird : 0 < third M P := by
    unfold third Charges.cubic
    positivity
  have hflux : 0 < flux M P := by
    unfold flux Charges.flux
    positivity
  have hone : 0 < one p M P := by
    unfold one
    positivity
  have hmid : 0 < mid M (one p M P) := by
    unfold mid
    positivity
  have hgrid : 0 < grid P (third M P + one p M P) := by
    unfold grid
    positivity
  have hcompare : 0 < compare M P (one p M P) := by
    unfold compare
    positivity
  have htwo : 0 < two p M P := by
    change 0 < P^p * (mid M (one p M P) + compare M P (one p M P))
    exact mul_pos (pow_pos hP0 p) (add_pos hmid hcompare)
  refine ⟨hpoint, hstep, hsecond, hthird, hflux, hone, hmid, hcompare, htwo, ?_⟩
  unfold error
  positivity

end Tilt.Price

end TwistBand
