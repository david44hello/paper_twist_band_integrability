-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss
public import TwistBand.ShiftLaw
public import TwistBand.SeriesInversion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division RowLoss Spectral

private lemma rc_wave_norm (t x : ℝ) :
    ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma rc_coefficient_le (f : Fn) (v : ℝ) (n : ℤ) :
    ‖coefficient (row f v) n‖ ≤ rowPower 1 f v := by
  have hp : 0 < period := by
    unfold period
    positivity
  unfold coefficient rowPower
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [intervalIntegral.integral_of_le hp.le,
    intervalIntegral.integral_of_le hp.le]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  simp only [row, norm_mul, rc_wave_norm, mul_one, pow_one, le_refl]

private lemma rc_geometric_le {d : ℝ} (hd : 0 < d) (hsmall : d ≤ 1) :
    (1 - Real.exp (-d))⁻¹ ≤ 2 / d := by
  have he : Real.exp (-d) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d)
    (Real.exp_pos (-d)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hi
  have hj := mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr he.le)
  rw [← one_div, div_le_div_iff₀ (sub_pos.mpr he) hd]
  linarith only [hi, hj]

private lemma rc_sum_part {d B : ℝ} (hd : 0 < d) (hsmall : d ≤ 1)
    (hB : 0 ≤ B) (a : ℤ → ℂ) (s : Finset ℤ) (g : ℤ → ℕ)
    (hinj : Set.InjOn g (↑s : Set ℤ))
    (ha : ∀ n ∈ s, ‖a n‖ ≤ B * Real.exp (-d) ^ g n) :
    (∑ n ∈ s, ‖a n‖) ≤ B * (2 / d) := by
  have he : Real.exp (-d) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hg : HasSum (fun k : ℕ => Real.exp (-d) ^ k)
      (1 - Real.exp (-d))⁻¹ :=
    hasSum_geometric_of_lt_one (Real.exp_pos (-d)).le he
  calc
    (∑ n ∈ s, ‖a n‖)
        ≤ ∑ n ∈ s, B * Real.exp (-d) ^ g n :=
      Finset.sum_le_sum ha
    _ = B * ∑ k ∈ s.image g, Real.exp (-d) ^ k := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ B * (1 - Real.exp (-d))⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [← hg.tsum_eq]
      exact hg.summable.sum_le_tsum _ (fun k _ =>
        pow_nonneg (Real.exp_pos (-d)).le k)
    _ ≤ B * (2 / d) :=
      mul_le_mul_of_nonneg_left (rc_geometric_le hd hsmall) hB

private lemma rc_shift_norm {f : Fn} {R : ℝ} (hs : shiftLaw f R)
    (v : ℝ) (hv : |v| ≤ R) (n : ℤ) :
    ‖coefficient (row f v) n‖ =
      ‖coefficient (row f 0) n‖ * Real.exp (-(n : ℝ) * v) := by
  rw [hs v hv n, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private lemma rc_decay {f : Fn} {R d B v : ℝ}
    (hs : shiftLaw f R) (hb : rowBound 1 f R B)
    (hv : |v| ≤ R) (n : ℤ) (k : ℕ) (w : ℝ) (hw : |w| ≤ R)
    (he : (n : ℝ) * (w - v) = (k : ℝ) * (-d)) :
    ‖coefficient (row f v) n‖ ≤ B * Real.exp (-d) ^ k := by
  have hc : ‖coefficient (row f w) n‖ ≤ B := by
    refine (rc_coefficient_le f w n).trans ?_
    simpa only [pow_one] using hb w hw
  calc
    ‖coefficient (row f v) n‖ =
        ‖coefficient (row f w) n‖ * Real.exp (-d) ^ k := by
      rw [rc_shift_norm hs v hv n, rc_shift_norm hs w hw n,
        mul_assoc, ← Real.exp_natCast_mul, ← he, ← Real.exp_add]
      rw [show -(n : ℝ) * w + (n : ℝ) * (w - v) =
        -(n : ℝ) * v by ring]
    _ ≤ B * Real.exp (-d) ^ k :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.exp_pos _).le _)

private lemma rc_finset_bound {f : Fn} {r d B v : ℝ}
    (hd : 0 < d) (hsmall : d ≤ 1)
    (hs : shiftLaw f (r+d)) (hb : rowBound 1 f (r+d) B)
    (hv : |v| ≤ r) (s : Finset ℤ) :
    (∑ n ∈ s, ‖coefficient (row f v) n‖) ≤ 10 * B / d := by
  have hv' : |v| ≤ r + d := by linarith
  have hm : |v - d| ≤ r + d := by
    obtain ⟨hl, hu⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  have hp : |v + d| ≤ r + d := by
    obtain ⟨hl, hu⟩ := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith
  have hB : 0 ≤ B := by
    refine (norm_nonneg (coefficient (row f v) 0)).trans ?_
    refine (rc_coefficient_le f v 0).trans ?_
    simpa only [pow_one] using hb v hv'
  have hcast (m : ℤ) (hm' : 0 ≤ m) :
      (m.toNat : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm'
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n : ℤ => 0 ≤ n)]
  calc
    _ ≤ B * (2 / d) + B * (2 / d) := by
      apply add_le_add
      · refine rc_sum_part hd hsmall hB (coefficient (row f v)) _
          Int.toNat ?_ ?_
        · intro i hi j hj hij
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          omega
        · intro n hn
          have hn' : 0 ≤ n := (Finset.mem_filter.mp hn).2
          refine rc_decay (d := d) hs hb hv' n n.toNat (v - d) hm ?_
          rw [hcast n hn']
          ring
      · refine rc_sum_part hd hsmall hB (coefficient (row f v)) _
          (fun n => (-n).toNat) ?_ ?_
        · intro i hi j hj hij
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          change (-i).toNat = (-j).toNat at hij
          omega
        · intro n hn
          have hn' : ¬ 0 ≤ n := (Finset.mem_filter.mp hn).2
          refine rc_decay (d := d) hs hb hv' n (-n).toNat (v + d) hp ?_
          rw [hcast (-n) (by omega), Int.cast_neg]
          ring
    _ = 4 * B / d := by ring
    _ ≤ 10 * B / d := by
      exact div_le_div_of_nonneg_right (by linarith) hd.le

private lemma rc_row_continuous {f : Fn} {R v : ℝ}
    (hf : AnalyticOnNhd ℂ f (strip R) ∧ Function.Periodic f (period:ℂ)) (hv : |v| ≤ R) :
    Continuous (row f v) := by
  have hline : Continuous (fun x : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) := by
    fun_prop
  have hmem (x : ℝ) : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip R := by
    simpa [strip, Complex.mul_im] using hv
  exact hf.1.differentiableOn.continuousOn.comp_continuous hline hmem

private lemma rc_row_periodic {f : Fn} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (strip R) ∧ Function.Periodic f (period:ℂ)) (v : ℝ) :
    Function.Periodic (row f v) period := by
  intro x
  unfold row
  rw [Complex.ofReal_add, add_right_comm]
  exact hf.2 _

theorem complex_row_to_sup {f : Fn} {r d B : ℝ} (hd : 0 < d) (hsmall : d ≤ 1)
    (hf : AnalyticOnNhd ℂ f (strip (r+d)) ∧ Function.Periodic f (period:ℂ)) (hb : rowBound 1 f (r+d) B) :
    supBound f r (10 * B / d) := by
  intro z hz
  change |z.im| ≤ r at hz
  have hr : 0 < r + d := by
    linarith [abs_nonneg z.im]
  have hv : |z.im| ≤ r + d := by linarith
  have hshift := coefficient_shift_complex hr hf
  have hfin (s : Finset ℤ) :
      (∑ n ∈ s, ‖coefficient (row f z.im) n‖) ≤ 10 * B / d :=
    rc_finset_bound hd hsmall hshift hb hz s
  have hs : Summable (fun n : ℤ => ‖coefficient (row f z.im) n‖) := by
    exact summable_of_sum_le (fun _ => norm_nonneg _) hfin
  have hsum : (∑' n : ℤ, ‖coefficient (row f z.im) n‖) ≤ 10 * B / d :=
    le_of_tendsto hs.hasSum (Eventually.of_forall hfin)
  have hinv := wave_inversion (row f z.im) (rc_row_continuous hf hv)
    (rc_row_periodic hf z.im) hs z.re
  have heval : row f z.im z.re = f z := by
    unfold row
    rw [Complex.re_add_im]
  rw [heval] at hinv
  have hs' : Summable (fun n : ℤ =>
      ‖coefficient (row f z.im) n * wave n z.re‖) := by
    simpa only [norm_mul, rc_wave_norm, mul_one] using hs
  rw [← hinv]
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  simpa only [norm_mul, rc_wave_norm, mul_one] using hsum

theorem row_to_sup {f : Fn} {r d B : ℝ} (hd : 0 < d) (hsmall : d ≤ 1)
    (hf : StripFunction (r+d) f) (hb : rowBound 1 f (r+d) B) :
    supBound f r (10 * B / d) :=
  complex_row_to_sup hd hsmall ⟨hf.1,hf.2.1⟩ hb

end TwistBand
