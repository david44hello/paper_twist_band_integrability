-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem fixed_solve (h0 : total q (fun j => (a j)⁻¹) ≠ 0)
    (ha : ∀ j < q, a j ≠ 0) (B F : Vec) :
    fixed q (solve q a B F) ∧ system q a B F (solve q a B F) := by
  have hsum (G : Vec) (C : ℂ) :
      total q (fun j => (G j + C) / a j) =
        total q (fun j => G j / a j) +
          C * total q (fun j => (a j)⁻¹) := by
    unfold total integrate
    simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hflux (j : ℕ) (hj : j < q) :
      a j * solve q a B F j + B j =
        balance q a (primitive B F) - integrate F (j + 1) := by
    rw [solve, if_pos hj, mul_comm (a j), div_mul_cancel₀ _ (ha j hj)]
    unfold primitive
    ring
  constructor
  · constructor
    · calc
        total q (solve q a B F) =
            total q (fun j =>
              (primitive B F j + balance q a (primitive B F)) / a j) := by
          unfold total integrate
          apply Finset.sum_congr rfl
          intro j hj
          rw [solve, if_pos (Finset.mem_range.mp hj)]
        _ = 0 := by
          rw [hsum, balance, div_mul_cancel₀ _ h0, add_neg_cancel]
    · intro j hj
      rw [solve, if_neg (not_lt.mpr hj)]
  · intro j hj hjq
    have hstep : integrate F (j + 1) = integrate F j + F j := by
      unfold integrate
      rw [Finset.sum_range_succ]
    rw [hflux j hjq, hflux (j - 1) (by omega), Nat.sub_add_cancel hj, hstep]
    ring

end Chain

end TwistBand
