-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem solve_sub (q : ℕ) (a B F C G : Vec) :
    solve q a (B-C) (F-G) = solve q a B F - solve q a C G := by
  have hprim : ∀ j : ℕ, primitive (B-C) (F-G) j =
      primitive B F j - primitive C G j := by
    intro j
    simp only [primitive, integrate, Pi.sub_apply, Finset.sum_sub_distrib]
    ring
  have hbal : balance q a (primitive (B-C) (F-G)) =
      balance q a (primitive B F) - balance q a (primitive C G) := by
    simp only [balance, total, integrate, hprim, sub_div, Finset.sum_sub_distrib]
    ring
  funext j
  by_cases hj : j < q
  · simp only [Pi.sub_apply, solve, if_pos hj, hprim, hbal]
    ring
  · simp [solve, hj]

end Chain

end TwistBand
