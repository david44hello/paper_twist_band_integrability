-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

private lemma abs_le_twice_exp_sub_one (x : ℝ) (hx : |x| ≤ 1) :
    |x| ≤ 2 * |Real.exp x - 1| := by
  have hp := Real.add_one_le_exp x
  have hn := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x))
    (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hn
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hm := mul_le_mul_of_nonneg_left (neg_le_abs (Real.exp x - 1))
    (show 0 ≤ -x + 1 by linarith)
  have hb := mul_le_mul_of_nonneg_right
    (show -x + 1 ≤ 2 by linarith) (abs_nonneg (Real.exp x - 1))
  apply abs_le.mpr
  constructor
  · nlinarith only [hn, hm.trans hb]
  · linarith only [hp, le_abs_self (Real.exp x - 1),
      abs_nonneg (Real.exp x - 1)]

private lemma wave_split (a : ℝ) (t : ℂ) :
    wave a t = (Real.exp (-(a * t.im)) : ℂ) * wave a t.re := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma wave_real_norm (a x : ℝ) :
    ‖wave a x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma radial_chord_bounds (r : ℝ) (hr : 0 ≤ r)
    (u : ℂ) (hu : ‖u‖ = 1) :
    |r - 1| ≤ ‖(r : ℂ) * u - 1‖ ∧
    ‖u - 1‖ ≤ 2 * ‖(r : ℂ) * u - 1‖ := by
  have h : |r - 1| ≤ ‖(r : ℂ) * u - 1‖ := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, hu, mul_one, norm_one] using
      (abs_norm_sub_norm_le ((r : ℂ) * u) (1 : ℂ))
  have hd : ‖(r : ℂ) * u - u‖ = |r - 1| := by
    rw [← sub_one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨h, ?_⟩
  have ht := norm_sub_le ((r : ℂ) * u - 1) ((r : ℂ) * u - u)
  rw [show (r : ℂ) * u - 1 - ((r : ℂ) * u - u) = u - 1 by ring,
    hd] at ht
  linarith only [ht, h]

theorem chord {n : ℤ} {t : ℂ} (h : |(n:ℝ)*t.im| ≤ 1) :
    coord t n ≤ 8 * ‖delta n t‖ := by
  have hb : |Real.exp (-((n : ℝ) * t.im)) - 1| ≤ ‖delta n t‖ ∧
      ‖multiplier t.re n‖ ≤ 2 * ‖delta n t‖ := by
    unfold delta multiplier
    rw [wave_split (n : ℝ) t]
    exact radial_chord_bounds _ (Real.exp_pos _).le _
      (wave_real_norm (n : ℝ) t.re)
  have him := abs_le_twice_exp_sub_one (-((n : ℝ) * t.im))
    (by rw [abs_neg]; exact h)
  rw [abs_neg] at him
  have hpi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  have hphase := mul_le_mul_of_nonneg_right hpi
    (abs_nonneg (phase t.re n))
  unfold coord
  apply max_le
  · linarith only [hphase, multiplier_sine t.re n, hb.2,
      norm_nonneg (delta n t)]
  · linarith only [him, hb.1, norm_nonneg (delta n t)]

end Disk

end TwistBand
