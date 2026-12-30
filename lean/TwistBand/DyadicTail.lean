-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Dyadic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Dyadic
variable {f g : ℕ → ℝ} {B n : ℕ}

private lemma sq_le_dyadic (n : ℕ) (hn : 32 ≤ n) :
    (n : ℝ)^2 ≤ (2 : ℝ)^n / 4096 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1)^2 ≤ 2 * (k : ℝ)^2 := by
      nlinarith only [hk', sq_nonneg ((k : ℝ) - 2)]
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    linarith only [ih, hstep]

private lemma mesh_mul_count (n : ℕ) :
    mesh n * (count n : ℝ) = (2 : ℝ)^n / 4096 := by
  unfold mesh count
  push_cast
  rw [pow_succ (4 : ℝ) n]
  calc
    _ = ((1 / 2 : ℝ)^n * (4 : ℝ)^n) / 4096 := by ring
    _ = _ := by
      rw [← mul_pow]
      norm_num

theorem tail_small : ∀ᶠ n : ℕ in atTop,
    Real.exp (-(mesh n)*(count n:ℝ)) ≤ tol n := by
  filter_upwards [eventually_ge_atTop (32 : ℕ)] with n hn
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [neg_mul, mesh_mul_count, tol,
    ← Real.exp_log (show 0 < (1 / 2 : ℝ)^(n^2) by positivity),
    Real.exp_le_exp, Real.log_pow, one_div, Real.log_inv,
    mul_neg, neg_le_neg_iff, Nat.cast_pow]
  calc
    (n : ℝ)^2 * Real.log 2 ≤ (n : ℝ)^2 * 1 :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ = (n : ℝ)^2 := mul_one _
    _ ≤ (2 : ℝ)^n / 4096 := sq_le_dyadic n hn

end Joint.Dyadic

end TwistBand
