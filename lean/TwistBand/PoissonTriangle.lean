-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.WaveReproduce

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}

private lemma three_terms_pointwise {n : ℕ} (hn : n = 1 ∨ n = 2)
    {a b : ℂ} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c)
    (u v w : ℂ) :
    ‖a*u + a*v - b*w‖^n ≤
      ((3*c)^n / 3) * (‖u‖^n + ‖v‖^n + ‖w‖^n) := by
  have ht : ‖a*u + a*v - b*w‖ ≤ c * (‖u‖ + ‖v‖ + ‖w‖) := by
    calc
      ‖a*u + a*v - b*w‖ ≤ ‖a*u + a*v‖ + ‖b*w‖ :=
        norm_sub_le _ _
      _ ≤ ‖a*u‖ + ‖a*v‖ + ‖b*w‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a‖ * ‖u‖ + ‖a‖ * ‖v‖ + ‖b‖ * ‖w‖ := by
        rw [norm_mul, norm_mul, norm_mul]
      _ ≤ c * ‖u‖ + c * ‖v‖ + c * ‖w‖ :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right ha (norm_nonneg u))
            (mul_le_mul_of_nonneg_right ha (norm_nonneg v)))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg w))
      _ = c * (‖u‖ + ‖v‖ + ‖w‖) := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) ht n).trans ?_
  rcases hn with rfl | rfl
  · exact le_of_eq (by ring)
  · have hsq : (‖u‖ + ‖v‖ + ‖w‖)^2 ≤
        3 * (‖u‖^2 + ‖v‖^2 + ‖w‖^2) := by
      nlinarith only [sq_nonneg (‖u‖ - ‖v‖),
        sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]
    calc
      (c * (‖u‖ + ‖v‖ + ‖w‖))^2 =
          c^2 * (‖u‖ + ‖v‖ + ‖w‖)^2 := by ring
      _ ≤ c^2 * (3 * (‖u‖^2 + ‖v‖^2 + ‖w‖^2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      _ = ((3*c)^2 / 3) * (‖u‖^2 + ‖v‖^2 + ‖w‖^2) := by ring

theorem three_terms {h : ℝ → ℂ} {n : ℕ} (hn : n=1 ∨ n=2)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf1 : power n f ≤ B^n) (hg1 : power n g ≤ B^n) (hh1 : power n h ≤ B^n)
    {a b : ℂ} {c : ℝ} (hB : 0 ≤ B) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    power n (fun x => a*f x + a*g x - b*h x) ≤ (3*c*B)^n := by
  have hp : 0 ≤ period := by
    unfold period
    positivity
  have hc : 0 ≤ c := (norm_nonneg a).trans ha
  let K : ℝ := (3*c)^n / 3
  have hK : 0 ≤ K := by
    unfold K
    positivity
  have hfi : IntervalIntegrable (fun x => ‖f x‖^n) volume 0 period :=
    (hf.norm.pow n).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun x => ‖g x‖^n) volume 0 period :=
    (hg.norm.pow n).intervalIntegrable _ _
  have hhi : IntervalIntegrable (fun x => ‖h x‖^n) volume 0 period :=
    (hh.norm.pow n).intervalIntegrable _ _
  have hfg : IntervalIntegrable (fun x => ‖f x‖^n + ‖g x‖^n) volume 0 period :=
    hfi.add hgi
  have hL : Continuous (fun x => ‖a*f x + a*g x - b*h x‖^n) := by
    fun_prop
  have hR : Continuous (fun x => K * (‖f x‖^n + ‖g x‖^n + ‖h x‖^n)) := by
    fun_prop
  calc
    power n (fun x => a*f x + a*g x - b*h x) ≤
        (∫ x in (0:ℝ)..period, K * (‖f x‖^n + ‖g x‖^n + ‖h x‖^n)) / period := by
      unfold power
      apply div_le_div_of_nonneg_right _ hp
      exact intervalIntegral.integral_mono_on hp
        (hL.intervalIntegrable 0 period)
        (hR.intervalIntegrable 0 period)
        (fun x _ => three_terms_pointwise hn ha hb (f x) (g x) (h x))
    _ = K * (power n f + power n g + power n h) := by
      unfold power
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hfg hhi,
        intervalIntegral.integral_add hfi hgi]
      ring
    _ ≤ K * (B^n + B^n + B^n) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf1 hg1) hh1) hK
    _ = (3*c*B)^n := by
      unfold K
      rw [mul_pow (3*c) B]
      ring

end Poisson

end TwistBand
