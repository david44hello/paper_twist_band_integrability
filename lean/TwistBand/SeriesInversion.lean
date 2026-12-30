-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FourierUniqueness

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

private lemma series_period_pos : 0 < period := by
  unfold period
  positivity

private lemma series_wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma series_wave_end (n : ℤ) : wave n period = 1 := by
  unfold wave
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨n, ?_⟩
  unfold period
  push_cast
  ring

private lemma series_wave_periodic (n : ℤ) (x : ℝ) :
    wave n ((x + period : ℝ) : ℂ) = wave n x := by
  calc
    _ = wave n x * wave n period := by
      simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
    _ = _ := by rw [series_wave_end, mul_one]

private lemma series_wave_product (n m : ℤ) (x : ℝ) :
    wave n x * wave (-(m : ℝ)) x = wave (n - m : ℤ) x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma series_integral_wave_nonzero (n : ℤ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..period, wave n x) = 0 := by
  let c : ℂ := Complex.I * ((n : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => wave n y) (wave n x * c) x := by
    have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) ((1 : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    change HasDerivAt (fun y : ℝ => Complex.exp (c * y))
      (Complex.exp (c * x) * c) x
    simpa only [Complex.ofReal_one, mul_one, mul_comm] using
      (hr.const_mul c).cexp
  have hcont : Continuous (fun x : ℝ => wave n x * c) := by
    unfold wave
    fun_prop
  have hi :
      (∫ x in (0 : ℝ)..period, wave n x * c) =
        wave n period - wave n ((0 : ℝ) : ℂ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hcont.intervalIntegrable _ _)
  have hz : wave n ((0 : ℝ) : ℂ) = 1 := by
    simp [wave]
  rw [intervalIntegral.integral_mul_const, series_wave_end, hz, sub_self] at hi
  exact (mul_eq_zero.mp hi).resolve_right hc

private lemma series_integral_mode (a : ℂ) (n m : ℤ) :
    (∫ x in (0 : ℝ)..period,
      a * wave n x * wave (-(m : ℝ)) x) =
      if n = m then a * (period : ℂ) else 0 := by
  simp only [mul_assoc, series_wave_product]
  rw [intervalIntegral.integral_const_mul]
  by_cases h : n = m
  · subst n
    simp [wave, intervalIntegral.integral_const, Complex.real_smul]
  · rw [if_neg h, series_integral_wave_nonzero (n - m) (sub_ne_zero.mpr h),
      mul_zero]

private lemma series_integral_tsum (a : ℤ → ℂ)
    (hs : Summable (fun n : ℤ => ‖a n‖)) (m : ℤ) :
    (∫ x in (0 : ℝ)..period,
      ∑' n : ℤ, a n * wave n x * wave (-(m : ℝ)) x) =
    ∑' n : ℤ, ∫ x in (0 : ℝ)..period,
      a n * wave n x * wave (-(m : ℝ)) x := by
  let F : ℤ → ℝ → ℂ :=
    fun n x => a n * wave n x * wave (-(m : ℝ)) x
  have hcont (n : ℤ) : Continuous (F n) := by
    unfold F wave
    fun_prop
  have hnorm (n : ℤ) (x : ℝ) : ‖F n x‖ = ‖a n‖ := by
    simp only [F, norm_mul, series_wave_norm, mul_one]
  have hi (n : ℤ) :
      MeasureTheory.Integrable (F n)
        (volume.restrict (Ioc (0 : ℝ) period)) :=
    ((hcont n).intervalIntegrable (0 : ℝ) period).1
  have hsum : Summable (fun n : ℤ =>
      ∫ x, ‖F n x‖ ∂(volume.restrict (Ioc (0 : ℝ) period))) := by
    simp only [hnorm, MeasureTheory.integral_const, smul_eq_mul]
    exact hs.mul_left _
  simp only [intervalIntegral.integral_of_le series_period_pos.le]
  first
  | exact MeasureTheory.integral_tsum_of_summable_integral_norm hi hsum
  | exact (MeasureTheory.hasSum_integral_of_summable_integral_norm hi hsum).tsum_eq.symm

lemma series_coefficient (a : ℤ → ℂ)
    (hs : Summable (fun n : ℤ => ‖a n‖)) (m : ℤ) :
    coefficient (fun x : ℝ => ∑' n : ℤ, a n * wave n x) m = a m := by
  have hp : (period : ℂ) ≠ 0 := by
    exact_mod_cast series_period_pos.ne'
  have hw (x : ℝ) : Summable (fun n : ℤ => a n * wave n x) := by
    apply Summable.of_norm
    simpa only [norm_mul, series_wave_norm, mul_one] using hs
  have hmul (x : ℝ) :
      (∑' n : ℤ, a n * wave n x) * wave (-(m : ℝ)) x =
        ∑' n : ℤ, a n * wave n x * wave (-(m : ℝ)) x :=
    ((hw x).hasSum.mul_right (wave (-(m : ℝ)) x)).tsum_eq.symm
  unfold coefficient
  simp only [hmul]
  rw [series_integral_tsum a hs m]
  simp only [series_integral_mode]
  rw [tsum_eq_single m]
  · rw [if_pos rfl]
    exact (div_eq_iff hp).mpr rfl
  · intro n hn
    exact if_neg hn

lemma series_continuous (a : ℤ → ℂ)
    (hs : Summable (fun n : ℤ => ‖a n‖)) :
    Continuous (fun x : ℝ => ∑' n : ℤ, a n * wave n x) := by
  have hc (n : ℤ) : Continuous (fun x : ℝ => a n * wave n x) := by
    unfold wave
    fun_prop
  exact continuous_tsum hc hs (fun n x => by
    simp only [norm_mul, series_wave_norm, mul_one, le_refl])

lemma series_periodic (a : ℤ → ℂ) :
    Function.Periodic (fun x : ℝ => ∑' n : ℤ, a n * wave n x) period := by
  intro x
  apply tsum_congr
  intro n
  rw [series_wave_periodic]

theorem wave_inversion (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f period)
    (hs : Summable (fun n : ℤ => ‖coefficient f n‖)) (x : ℝ) :
    (∑' n : ℤ, coefficient f n * wave n x) = f x := by
  let g : ℝ → ℂ := fun y => ∑' n : ℤ, coefficient f n * wave n y
  have hg : Continuous g := series_continuous (coefficient f) hs
  have hgp : Function.Periodic g period := series_periodic (coefficient f)
  have he : ∀ n : ℤ, coefficient g n = coefficient f n :=
    series_coefficient (coefficient f) hs
  exact congrFun (eq_of_coefficients g f hg hf hgp hp he) x

end TwistBand
