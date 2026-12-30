-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskBlocks
public import TwistBand.DiskChord
public import TwistBand.DiskCount
public import TwistBand.DiskExhaust
public import TwistBand.DiskNearest
public import TwistBand.DiskPack
public import TwistBand.DiskPole
public import TwistBand.DiskRational
public import TwistBand.DiskRemove
public import TwistBand.DiskSeparation

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral
theorem separated_reciprocals {Q : ℕ} {η : ℝ} {x : ℝ} {t : ℂ}
    (hq : 0 < Q) (hη : 0 < η) (he : η ≤ 1) (J : Finset ℤ)
    (hgap : ∀ n ∈ J, η/(4*Q:ℝ) ≤ |phase x n|)
    (hsep : ∀ n ∈ J, ∀ m ∈ J, n ≠ m → 1/(Q:ℝ) ≤ |phase x n-phase x m|)
    (hchord : ∀ n ∈ J, |phase x n| ≤ 8 * ‖delta n t‖) :
    (∑ n ∈ J, (‖delta n t‖^2)⁻¹) ≤ (64*Q/η:ℝ)^2 := by
  have hQ : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hq
  have hd : 0 < η / (4*Q : ℝ) := by positivity
  have hdQ : η / (4*Q : ℝ) ≤ 1 / (Q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Q : ℝ)) hQ]
    linarith only [hQ, mul_le_mul_of_nonneg_right he hQ.le]
  have hgrid := grid_inverse_square_bound J (phase x) (η / (4*Q : ℝ))
    hd hgap (fun n hn m hm hnm => hdQ.trans (hsep n hn m hm hnm))
  calc
    (∑ n ∈ J, (‖delta n t‖^2)⁻¹)
        ≤ ∑ n ∈ J, 64 * (phase x n ^ 2)⁻¹ := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hp : 0 < |phase x n| := hd.trans_le (hgap n hn)
          have hp2 : 0 < phase x n ^ 2 := by
            simpa only [sq_abs] using pow_pos hp 2
          have hs : phase x n ^ 2 ≤ 64 * ‖delta n t‖ ^ 2 := by
            calc
              phase x n ^ 2 = |phase x n| ^ 2 := (sq_abs _).symm
              _ ≤ (8 * ‖delta n t‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (hchord n hn) 2
              _ = 64 * ‖delta n t‖ ^ 2 := by ring
          have ht2 : 0 < ‖delta n t‖ ^ 2 := by
            linarith only [hp2, hs]
          rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ ht2 hp2, one_mul]
          exact hs
    _ = 64 * ∑ n ∈ J, (phase x n ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
    _ ≤ 64 * (4 / (η / (4*Q : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgrid (by norm_num)
    _ = (64*Q/η:ℝ)^2 := by
          field_simp <;> ring

end Disk

end TwistBand
