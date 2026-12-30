-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Grid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Divisors Spectral

private theorem inverse_square_of_sine {x y : ℝ}
    (hx : 0 < |x|) (hy : (2 / Real.pi) * |x| ≤ y) :
    (y ^ 2)⁻¹ ≤ (Real.pi / 2) ^ 2 * (x ^ 2)⁻¹ := by
  have hp : 0 < (2 / Real.pi) * |x| := by positivity
  calc
    (y ^ 2)⁻¹ ≤ (((2 / Real.pi) * |x|) ^ 2)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hp 2)
          (pow_le_pow_left₀ hp.le hy 2)
    _ = (Real.pi / 2) ^ 2 * (x ^ 2)⁻¹ := by
      rw [mul_pow, sq_abs, mul_inv_rev, mul_comm, ← inv_pow, inv_div]

theorem grid_bound_of_gap {α c τ : ℝ} (hc : 0 < c) (ht : 2 ≤ τ)
    (hsine : ∀ n : ℤ, (2 / Real.pi) * |phase α n| ≤ ‖multiplier α n‖)
    (hsep : ∀ Q : ℕ, 0 < Q → test α c τ Q → ∀ k : ℕ, ∀ s : Finset ℤ,
      (∀ n ∈ s, n ≠ 0 ∧ n.natAbs ≤ (k+1)*Q) →
      let d := c / ((Q : ℝ)*(3*((k:ℝ)+1)) ^ τ)
      (∀ i ∈ s, d ≤ |phase α i|) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |phase α i - phase α j|)) :
    ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → test α c τ Q → gridBound α C B Q := by
  let C : ℝ := 4 * (Real.pi / 2) ^ 2 * ((3 : ℝ) ^ τ) ^ 2 / c ^ 2
  have hC : 0 < C := by
    unfold C
    positivity
  refine ⟨C, 2 * ⌈τ⌉₊, hC, ?_⟩
  intro Q hQ htest k s hs
  let d : ℝ := c / ((Q : ℝ) * (3 * ((k : ℝ) + 1)) ^ τ)
  have hd : 0 < d := by
    unfold d
    positivity
  obtain ⟨hx, hpair⟩ := hsep Q hQ htest k s hs
  have hgrid := grid_inverse_square_bound s (phase α) d hd hx hpair
  have hk : 1 ≤ (k : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hpow : ((k : ℝ) + 1) ^ τ ≤ ((k : ℝ) + 1) ^ ⌈τ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil τ)
  calc
    (∑ n ∈ s, (‖multiplier α n‖ ^ 2)⁻¹)
        ≤ ∑ n ∈ s, (Real.pi / 2) ^ 2 * (phase α n ^ 2)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          exact inverse_square_of_sine (lt_of_lt_of_le hd (hx n hn)) (hsine n)
    _ = (Real.pi / 2) ^ 2 * ∑ n ∈ s, (phase α n ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
    _ ≤ (Real.pi / 2) ^ 2 * (4 / d ^ 2) :=
          mul_le_mul_of_nonneg_left hgrid (sq_nonneg _)
    _ = C * Q ^ 2 * (((k : ℝ) + 1) ^ τ) ^ 2 := by
          unfold C d
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3)
            (by positivity : 0 ≤ (k : ℝ) + 1)]
          simp only [Nat.cast_pow, div_eq_mul_inv, mul_pow, mul_inv_rev,
            inv_pow, inv_inv]
          ring
    _ ≤ C * Q ^ 2 * ((k : ℝ) + 1) ^ (2 * ⌈τ⌉₊) := by
          rw [Nat.mul_comm 2 ⌈τ⌉₊, pow_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hpow 2) (by positivity)

end TwistBand
