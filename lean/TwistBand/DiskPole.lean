-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

private lemma close_integers_eq {x : ℝ} {i j : ℤ}
    (hi : |x - (i : ℝ)| ≤ 1 / 2)
    (hj : |x - (j : ℝ)| ≤ 1 / 10) :
    i = j := by
  obtain ⟨hil, hiu⟩ := abs_le.mp hi
  obtain ⟨hjl, hju⟩ := abs_le.mp hj
  have h₁ : (i : ℝ) < (j : ℝ) + 1 := by linarith
  have h₂ : (j : ℝ) < (i : ℝ) + 1 := by linarith
  have h₃ : i < j + 1 := by exact_mod_cast h₁
  have h₄ : j < i + 1 := by exact_mod_cast h₂
  omega

private lemma round_eq_of_period_error {x : ℝ} {i : ℤ}
    (h : |x - (i : ℝ) * period| ≤ 1 / 5) :
    round (x / period) = i := by
  have hper : (2 : ℝ) ≤ period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hp : 0 < period := by linarith
  have hdiv : x / period - (i : ℝ) =
      (x - (i : ℝ) * period) / period := by
    field_simp <;> ring
  have hi : |x / period - (i : ℝ)| ≤ 1 / 10 := by
    rw [hdiv, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  exact close_integers_eq (abs_sub_round (x / period)) hi

theorem pole_control {Q K : ℕ} {α d : ℝ} {n : ℤ} (hq : 0 < Q)
    (hk : K ≤ Q) (hd : d ≤ width Q) (hr : retained K Q n)
    {j : ℤ} (hj : |center n j - α| ≤ d) :
    |phase α n| ≤ (K:ℝ)*(1/(Q:ℝ)) ∧
    ∀ i : ℤ, |center n i - α| ≤ d → i = j := by
  have hqR : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hkR : (K : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hk
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hr.1
  have hn : |(n : ℝ)| ≤ 2 * (K : ℝ) * (Q : ℝ) := by
    have hnat : n.natAbs ≤ 2 * K * Q := hr.2
    have hint : |n| ≤ ((2 * K * Q : ℕ) : ℤ) := by
      rw [abs_le]
      omega
    exact_mod_cast hint
  have hbound (i : ℤ) (hi : |center n i - α| ≤ d) :
      |(n : ℝ) * α - (i : ℝ) * period| ≤
        (K : ℝ) / (5 * (Q : ℝ)) := by
    have hmul : center n i * (n : ℝ) = (i : ℝ) * period := by
      unfold center
      exact div_mul_cancel₀ _ hn0
    have hw : 0 ≤ width Q :=
      (abs_nonneg (center n i - α)).trans (hi.trans hd)
    calc
      |(n : ℝ) * α - (i : ℝ) * period|
          = |(α - center n i) * (n : ℝ)| := by
            rw [sub_mul, hmul, mul_comm α (n : ℝ)]
      _ = |center n i - α| * |(n : ℝ)| := by
            rw [abs_mul, abs_sub_comm α (center n i)]
      _ ≤ width Q * (2 * (K : ℝ) * (Q : ℝ)) :=
            mul_le_mul (hi.trans hd) hn (abs_nonneg _) hw
      _ = (K : ℝ) / (5 * (Q : ℝ)) := by
            unfold width
            field_simp <;> ring
  have hsmall : (K : ℝ) / (5 * (Q : ℝ)) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * (Q : ℝ))]
    linarith
  have hround (i : ℤ) (hi : |center n i - α| ≤ d) :
      round ((n : ℝ) * α / period) = i :=
    round_eq_of_period_error ((hbound i hi).trans hsmall)
  constructor
  · unfold phase
    rw [hround j hj]
    refine (hbound j hj).trans ?_
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by positivity) hqR (by linarith)
  · intro i hi
    exact (hround i hi).symm.trans (hround j hj)

end Disk

end TwistBand
