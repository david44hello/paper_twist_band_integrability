-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Chain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem fixed_unique (h0 : total q (fun j => (a j)⁻¹) ≠ 0)
    (ha : ∀ j < q, a j ≠ 0) (hd : fixed q D) (hg : fixed q G)
    (hs : system q a B F D) (ht : system q a B F G) : D = G := by
  let K : ℂ := a 0 * (D 0 - G 0)
  have hflux : ∀ j : ℕ, j < q → a j * (D j - G j) = K := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have hD := hs (j + 1) (Nat.succ_pos j) hj
      have hG := ht (j + 1) (Nat.succ_pos j) hj
      simp only [Nat.add_sub_cancel] at hD hG
      calc
        a (j + 1) * (D (j + 1) - G (j + 1))
            = a j * (D j - G j) := by
              linear_combination hD - hG
        _ = K := ih (Nat.lt_trans (Nat.lt_succ_self j) hj)
  have hdiff : ∀ j : ℕ, j < q → D j - G j = K * (a j)⁻¹ := by
    intro j hj
    rw [← hflux j hj, mul_comm (a j) (D j - G j), mul_assoc,
      mul_inv_cancel₀ (ha j hj), mul_one]
  have hsum : K * total q (fun j => (a j)⁻¹) = 0 := by
    calc
      K * total q (fun j => (a j)⁻¹)
          = ∑ j ∈ Finset.range q, K * (a j)⁻¹ := by
            unfold total integrate
            rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range q, (D j - G j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact (hdiff j (Finset.mem_range.mp hj)).symm
      _ = total q D - total q G := by
        unfold total integrate
        rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hd.1, hg.1, sub_zero]
  have hK : K = 0 := (mul_eq_zero.mp hsum).resolve_right h0
  funext j
  by_cases hj : j < q
  · apply sub_eq_zero.mp
    rw [hdiff j hj, hK, zero_mul]
  · have hj' : q ≤ j := le_of_not_gt hj
    exact (hd.2 j hj').trans (hg.2 j hj').symm

end Chain

end TwistBand
