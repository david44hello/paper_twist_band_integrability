-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

theorem separated {α x : ℝ} {Q : ℕ} (h : Scale α Q) (hx : |x - α| ≤ width Q)
    {n : ℤ} (hn : n ≠ 0) (hs : 4*n.natAbs ≤ Q) (i : ℤ) :
    1/(Q:ℝ) ≤ |(n:ℝ)*x - (i:ℝ)*period| := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by
    exact_mod_cast h.pos
  have hper : 6 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hper0 : period ≠ 0 := by
    linarith
  obtain ⟨p, hp, ha⟩ := h.approx
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hs' : 2 * n.natAbs ≤ Q := by omega
  have hgrid (z : ℤ) :
      period / (2 * (Q : ℝ)) ≤
        |(n.natAbs : ℝ) * α - (z : ℝ) * period| := by
    have hg := convergent_grid_lower (θ := α / period) h.pos hp hn' hs' ha z
    rw [div_mul_cancel₀ _ hper0] at hg
    exact hg
  have hnQ : (n.natAbs : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (show n.natAbs ≤ Q by omega)
  have herr : |(n.natAbs : ℝ) * (x - α)| ≤ 1 / (Q : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n.natAbs)]
    calc
      _ ≤ (Q : ℝ) * width Q :=
        mul_le_mul hnQ hx (abs_nonneg _) hQ.le
      _ ≤ 1 / (Q : ℝ) := by
        unfold width
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hQ]
        nlinarith [sq_nonneg (Q : ℝ)]
  have hlo : 1 / (Q : ℝ) + 1 / (Q : ℝ) ≤ period / (2 * (Q : ℝ)) := by
    rw [← add_div, div_le_div_iff₀ hQ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hper hQ]
  have hsep (z : ℤ) :
      1 / (Q : ℝ) ≤ |(n.natAbs : ℝ) * x - (z : ℝ) * period| := by
    have ht := abs_sub_le ((n.natAbs : ℝ) * α)
      ((n.natAbs : ℝ) * x) ((z : ℝ) * period)
    rw [abs_sub_comm ((n.natAbs : ℝ) * α) ((n.natAbs : ℝ) * x),
      ← mul_sub] at ht
    linarith only [hlo, hgrid z, ht, herr]
  have hsign : n = (n.natAbs : ℤ) ∨ n = -(n.natAbs : ℤ) := by
    omega
  rcases hsign with hpos | hneg
  · rw [hpos, Int.cast_natCast]
    exact hsep i
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    have hi := hsep (-i)
    rw [Int.cast_neg] at hi
    calc
      _ ≤ |(n.natAbs : ℝ) * x - -(i : ℝ) * period| := hi
      _ = |-(n.natAbs : ℝ) * x - (i : ℝ) * period| := by
        rw [← abs_neg ((n.natAbs : ℝ) * x - -(i : ℝ) * period)]
        congr 1
        ring

end Disk

end TwistBand
