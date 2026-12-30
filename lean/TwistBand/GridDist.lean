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

private lemma retained_mul_width_le {K Q : ℕ} {n : ℤ}
    (hq : 0 < Q) (hk : K ≤ Q) (hr : retained K Q n) :
    |(n : ℝ)| * width Q ≤ 1 / 5 := by
  have hq' : (0 : ℝ) < Q := by exact_mod_cast hq
  have hnat : n.natAbs ≤ 2 * Q * Q :=
    hr.2.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hk))
  have hn : |(n : ℝ)| ≤ 2 * (Q : ℝ) * Q := by
    have hb : (n.natAbs : ℝ) ≤ 2 * (Q : ℝ) * Q := by
      exact_mod_cast hnat
    refine le_trans ?_ hb
    apply abs_le.mpr
    constructor
    · exact_mod_cast (show -(n.natAbs : ℤ) ≤ n by omega)
    · rw [← Int.cast_natCast]
      exact Int.cast_le.mpr (show n ≤ (n.natAbs : ℤ) by omega)
  unfold width
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity : 0 < 10 * (Q : ℝ)^2)).2
  linarith only [hn]

private lemma round_period_near {x : ℝ} {i : ℤ}
    (hx : |x - (i : ℝ) * period| ≤ 2 / 5) :
    round (x / period) = i := by
  have hp : 1 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have hp0 : 0 < period := by linarith
  have heq : x / period - (i : ℝ) =
      (x - (i : ℝ) * period) / period := by
    rw [sub_div, mul_div_cancel_right₀ _ hp0.ne']
  have hi : |x / period - (i : ℝ)| < 1 / 2 := by
    rw [heq, abs_div, abs_of_pos hp0]
    apply (div_lt_iff₀ hp0).2
    linarith only [hx, hp]
  have hr : |x / period - (round (x / period) : ℝ)| ≤ 1 / 2 := by
    apply abs_sub_round
  obtain ⟨hil, hiu⟩ := abs_lt.mp hi
  obtain ⟨hrl, hru⟩ := abs_le.mp hr
  have ha : (round (x / period) : ℝ) < (i : ℝ) + 1 := by
    linarith only [hiu, hrl]
  have hb : (i : ℝ) < (round (x / period) : ℝ) + 1 := by
    linarith only [hil, hru]
  have ha' : round (x / period) < i + 1 := by exact_mod_cast ha
  have hb' : i < round (x / period) + 1 := by exact_mod_cast hb
  omega

theorem near_delta {α d : ℝ} {K Q : ℕ} {n i : ℤ} (hq : 0 < Q)
    (hk : K ≤ Q) (hd : d ≤ width Q) (hr : retained K Q n)
    (hj : |center n i - α| ≤ d) {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d) :
    |(n:ℝ)| * ‖t - (center n i:ℂ)‖ ≤ 16 * ‖delta n t‖ := by
  have hw := retained_mul_width_le hq hk hr
  have hre : |t.re - α| ≤ d := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (t - (α : ℂ))).trans ht
  have him : |t.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α : ℂ))).trans ht
  have hdist : |t.re - center n i| ≤ width Q + width Q := by
    obtain ⟨ha, hb⟩ := abs_le.mp (hre.trans hd)
    obtain ⟨hc, he⟩ := abs_le.mp (hj.trans hd)
    apply abs_le.mpr
    constructor
    · linarith only [ha, he]
    · linarith only [hb, hc]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hr.1
  have hcenter : (n : ℝ) * center n i = (i : ℝ) * period := by
    rw [center, mul_comm (n : ℝ), div_mul_cancel₀ _ hn]
  have herr : (n : ℝ) * t.re - (i : ℝ) * period =
      (n : ℝ) * (t.re - center n i) := by
    rw [mul_sub, hcenter]
  have hround : round ((n : ℝ) * t.re / period) = i := by
    apply round_period_near
    rw [herr, abs_mul]
    refine (mul_le_mul_of_nonneg_left hdist (abs_nonneg (n : ℝ))).trans ?_
    rw [mul_add]
    linarith only [hw]
  have hphase : |phase t.re n| = |(n : ℝ)| * |t.re - center n i| := by
    rw [phase, hround, herr, abs_mul]
  have him' : |(n : ℝ) * t.im| ≤ 1 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (him.trans hd) (abs_nonneg (n : ℝ))).trans ?_
    linarith only [hw]
  have hc := chord (n := n) (t := t) him'
  unfold coord at hc
  obtain ⟨hc₁, hc₂⟩ := max_le_iff.mp hc
  have hnorm : ‖t - (center n i : ℂ)‖ ≤ |t.re - center n i| + |t.im| := by
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero] using
      Complex.norm_le_abs_re_add_abs_im (t - (center n i : ℂ))
  refine (mul_le_mul_of_nonneg_left hnorm (abs_nonneg (n : ℝ))).trans ?_
  rw [mul_add, ← hphase, ← abs_mul]
  linarith only [hc₁, hc₂]

end Disk

end TwistBand
