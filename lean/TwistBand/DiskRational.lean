-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem rational_nonzero {q : ℕ} {i n : ℤ} (hq : 0 < q)
    (hn : phase (center q i) n ≠ 0) :
    1/(q:ℝ) ≤ |phase (center q i) n| := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hc : (q : ℝ) * center q i = (i : ℝ) * period := by
    unfold center
    rw [Int.cast_natCast, mul_comm, div_mul_cancel₀ _ hq'.ne']
  let z : ℤ := n * i - (q : ℤ) * round ((n : ℝ) * center q i / period)
  have hmul : (q : ℝ) * phase (center q i) n = (z : ℝ) * period := by
    simp only [phase, z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [mul_sub, mul_left_comm (q : ℝ) (n : ℝ), hc]
    ring
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hmul
    exact (mul_ne_zero hq'.ne' hn) hmul
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hpos : 0 < |z| := abs_pos.mpr hz
    have h : (1 : ℤ) ≤ |z| := by omega
    exact_mod_cast h
  have hp : (1 : ℝ) ≤ period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hp0 : 0 < period := lt_of_lt_of_le zero_lt_one hp
  apply (div_le_iff₀ hq').2
  calc
    (1 : ℝ) ≤ |(z : ℝ)| := hz1
    _ = |(z : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |(z : ℝ)| * period :=
      mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = |(z : ℝ) * period| := by rw [abs_mul, abs_of_pos hp0]
    _ = |phase (center q i) n| * (q : ℝ) := by
      rw [← hmul, abs_mul, abs_of_pos hq', mul_comm]

end Disk

end TwistBand
