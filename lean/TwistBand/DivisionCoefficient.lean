-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division
public import TwistBand.FourierPoly
public import TwistBand.FourierUniqueness

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Division

private lemma period_pos_division : 0 < period := by
  unfold period
  positivity

private lemma norm_wave_real_division (t x : ℝ) :
    ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma integral_wave_off_zero_division (k : ℤ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..period, wave k x) = 0 := by
  let c : ℂ := Complex.I * (k : ℝ)
  have hc : c ≠ 0 := by
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => wave k t) (wave k x * c) x := by
    have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
      change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) x
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [wave, c, mul_one] using (hx.const_mul c).cexp
  have hcont : Continuous (fun x : ℝ => wave k x * c) := by
    unfold wave
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => wave k x)
    (f' := fun x : ℝ => wave k x * c)
    (fun x _ => hd x) (hcont.intervalIntegrable 0 period)
  have hp : wave k period = 1 := by
    unfold wave
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    unfold period
    push_cast
    ring
  have hz : wave k (0 : ℝ) = 1 := by
    simp [wave]
  rw [intervalIntegral.integral_mul_const, hp, hz, sub_self] at hint
  exact (mul_eq_zero.mp hint).resolve_right hc

private lemma integral_wave_at_zero_division :
    (∫ x in (0 : ℝ)..period, wave ((0 : ℤ) : ℝ) x) = (period : ℂ) := by
  simp [wave, intervalIntegral.integral_const, Complex.real_smul]

private lemma wave_shift_pair_division (v x : ℝ) (m n : ℤ) :
    wave m (x + (v : ℂ) * Complex.I) * wave (-(n : ℝ)) x =
      (Real.exp (-(m : ℝ) * v) : ℂ) * wave ((m - n : ℤ) : ℝ) x := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (m : ℂ) * (v : ℂ) * Complex.I_sq

private lemma integral_tsum_row_division
    (F : ℤ → ℝ → ℂ) (hF : ∀ m, Continuous (F m))
    (b : ℤ → ℝ) (hb : Summable b)
    (hbound : ∀ m x, ‖F m x‖ ≤ b m) :
    (∫ x in (0 : ℝ)..period, ∑' m : ℤ, F m x) =
      ∑' m : ℤ, ∫ x in (0 : ℝ)..period, F m x := by
  have hp := period_pos_division.le
  have hi (m : ℤ) :
      IntegrableOn (F m) (Ioc (0 : ℝ) period) :=
    (hF m).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc (m : ℤ) :
      IntegrableOn (fun _ : ℝ => b m) (Ioc (0 : ℝ) period) :=
    (show Continuous (fun _ : ℝ => b m) from continuous_const).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsum :
      Summable (fun m : ℤ => ∫ x in Ioc (0 : ℝ) period, ‖F m x‖) := by
    refine Summable.of_nonneg_of_le
      (fun m => integral_nonneg fun x => norm_nonneg _) ?_ (hb.mul_left period)
    intro m
    calc
      (∫ x in Ioc (0 : ℝ) period, ‖F m x‖) ≤
          ∫ _x in Ioc (0 : ℝ) period, b m :=
        integral_mono (hi m).norm (hc m) (hbound m)
      _ = period * b m := by
        rw [← intervalIntegral.integral_of_le hp,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [intervalIntegral.integral_of_le hp]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hi hsum).symm

theorem coeff_solution {f : Fn} {α r v : ℝ} (hs : sumControl α f r) (hv : |v| ≤ r)
    (hshift : shiftLaw f r) (n : ℤ) :
    coefficient (row (solution α f) v) n = coefficient (row f v) n / symbol α n := by
  obtain ⟨b, hb, hbound⟩ := hs
  let a : ℤ → ℂ := fun m => coefficient (row f v) m / symbol α m
  let F : ℤ → ℝ → ℂ := fun m x =>
    a m * wave ((m - n : ℤ) : ℝ) x
  have hmem (x : ℝ) : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
    simpa [strip, Complex.mul_im] using hv
  have hpair (m : ℤ) (x : ℝ) :
      term α f m (x + (v : ℂ) * Complex.I) * wave (-(n : ℝ)) x =
        F m x := by
    dsimp only [F, a, term]
    rw [mul_assoc, wave_shift_pair_division, hshift v hv m]
    ring
  have hF (m : ℤ) : Continuous (F m) := by
    dsimp only [F, wave]
    fun_prop
  have hdom (m : ℤ) (x : ℝ) : ‖F m x‖ ≤ b m := by
    rw [← hpair m x, norm_mul, norm_wave_real_division, mul_one]
    exact hbound m _ (hmem x)
  have hpoint (x : ℝ) :
      row (solution α f) v x * wave (-(n : ℝ)) x =
        ∑' m : ℤ, F m x := by
    change (∑' m : ℤ, term α f m (x + (v : ℂ) * Complex.I)) *
      wave (-(n : ℝ)) x = _
    rw [← tsum_mul_right]
    exact tsum_congr fun m => hpair m x
  have hper : (period : ℂ) ≠ 0 := by
    exact_mod_cast period_pos_division.ne'
  change (∫ x in (0 : ℝ)..period,
    row (solution α f) v x * wave (-(n : ℝ)) x) / (period : ℂ) = a n
  simp_rw [hpoint]
  rw [integral_tsum_row_division F hF b hb hdom, tsum_eq_single n]
  · dsimp only [F]
    rw [intervalIntegral.integral_const_mul, sub_self,
      integral_wave_at_zero_division, mul_div_cancel_right₀ _ hper]
  · intro m hm
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul,
      integral_wave_off_zero_division (m - n) (sub_ne_zero.mpr hm), mul_zero]

end TwistBand
