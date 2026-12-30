-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff

private theorem mem_supported_scale {s : ℝ} (hs : 0 < s) (n : ℤ) :
    n ∈ supported s ↔ |(n : ℝ)| * s ≤ 1 := by
  rw [supported, Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs,
    ← one_div, le_div_iff₀ hs]

private theorem integral_wave_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ x in (0 : ℝ)..period, wave k x) = 0 := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  have he : Complex.exp (c * (period : ℂ)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨k, ?_⟩
    dsimp [c, period]
    push_cast
    ring
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x := by
    have h : HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) x := by
      apply ContinuousLinearMap.hasDerivAt
    have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
      have hfun : (fun t : ℝ => (t : ℂ)) = ⇑Complex.ofRealCLM := by
        funext t
        simp
      rw [hfun]
      simpa using h
    simpa only [mul_one] using (hx.const_mul c).cexp
  have hint : IntervalIntegrable
      (fun x : ℝ => Complex.exp (c * (x : ℂ)) * c) volume 0 period := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi :
      (∫ x in (0 : ℝ)..period, Complex.exp (c * (x : ℂ)) * c) =
        Complex.exp (c * (period : ℂ)) -
          Complex.exp (c * ((0 : ℝ) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint
  rw [intervalIntegral.integral_mul_const, he, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, sub_self] at hi
  simpa [wave, c] using (mul_eq_zero.mp hi).resolve_right hc

private theorem wave_shift_pair (v x : ℝ) (m n : ℤ) :
    wave m (x + (v : ℂ) * Complex.I) * wave (-(n : ℝ)) x =
      (Real.exp (-v*m) : ℂ) * wave ((m - n : ℤ) : ℝ) x := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (v : ℂ) * (m : ℂ) * Complex.I_mul_I

private theorem integral_wave_sum (S : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    (∫ x in (0 : ℝ)..period,
      ∑ m ∈ S, a m * wave ((m - n : ℤ) : ℝ) x) =
      ∑ m ∈ S, a m *
        (∫ x in (0 : ℝ)..period, wave ((m - n : ℤ) : ℝ) x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    simp only [Finset.sum_insert hm]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, ih]
    all_goals
      apply Continuous.intervalIntegrable
      unfold wave
      fun_prop

theorem coefficient_wave_sum (S : Finset ℤ) (a : ℤ → ℂ)
    (v : ℝ) (n : ℤ) (ha : n ∉ S → a n = 0) :
    coefficient (fun x => ∑ m ∈ S, a m * wave m (x + (v : ℂ)*Complex.I)) n =
      a n * Real.exp (-v*n) := by
  have hp : (period : ℂ) ≠ 0 := by
    have hp' : 0 < period := by
      unfold period
      exact mul_pos (by norm_num) Real.pi_pos
    exact_mod_cast hp'.ne'
  unfold coefficient
  apply (div_eq_iff hp).mpr
  have hsum (x : ℝ) :
      (∑ m ∈ S, a m * wave m (x + (v : ℂ)*Complex.I)) *
          wave (-(n : ℝ)) x =
        ∑ m ∈ S, a m * Real.exp (-v*m) * wave ((m - n : ℤ) : ℝ) x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, wave_shift_pair, ← mul_assoc]
  simp_rw [hsum]
  rw [integral_wave_sum S (fun m => a m * Real.exp (-v*m)) n,
    Finset.sum_eq_single n]
  · simp [wave, intervalIntegral.integral_const, Complex.real_smul]
  · intro m _ hmn
    rw [integral_wave_zero (m - n) (sub_ne_zero.mpr hmn), mul_zero]
  · intro hn
    simp [ha hn]

theorem coefficient_poly {χ : ℝ → ℝ} (hχ : ∀ t, 1 < |t| → χ t = 0)
    {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (v : ℝ) (n : ℤ) :
    coefficient (fun x => filterPoly χ s f (x + (v : ℂ)*Complex.I)) n =
      coefficient (fun x => Complex.ofReal (f x)) n * χ (s*n) * Real.exp (-v*n) := by
  let a : ℤ → ℂ := fun m =>
    coefficient (fun x => Complex.ofReal (f x)) m * χ (s*m)
  refine coefficient_wave_sum (supported s) a v n ?_
  intro hn
  have ht : 1 < |s * (n : ℝ)| := by
    rw [abs_mul, abs_of_pos hs, mul_comm]
    exact lt_of_not_ge (fun h => hn ((mem_supported_scale hs n).mpr h))
  simp [a, hχ _ ht]

theorem trig_filterPoly (χ : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    trig s 1 (filterPoly χ s f) := by
  refine ⟨supported s,
    fun n => coefficient (fun x => Complex.ofReal (f x)) n * χ (s*n),
    fun n hn => (mem_supported_scale hs n).mp hn, ?_⟩
  intro y
  simp [filterPoly, wave]

end TwistBand
