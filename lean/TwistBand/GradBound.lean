-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private theorem grad_integrand_bound {K u f : ℝ → ℝ} {L M : ℝ} (s y a : ℝ)
    (hl : boundedSpeed u L) (hm : majorant f (u y) M)
    (hd : ∀ x, |deriv u x| ≤ L)
    (hsh : |smooth K u s y - u y| ≤ L * |s| * mass1 K) :
    |K a * deriv u (y + s*a) *
      (deriv f (u (y + s*a)) - deriv f (smooth K u s y))| ≤
      M * L^2 * |s| * (|K a * a| + mass1 K * |K a|) := by
  have hshift : |u (y + s*a) - u y| ≤ L * (|s| * |a|) := by
    have h := hl.2 (y + s*a) y
    rw [show y + s*a - y = s*a by ring, abs_mul] at h
    exact h
  have hdiff :
      |deriv f (u (y + s*a)) - deriv f (smooth K u s y)| ≤
        M * (L * (|s| * |a|)) + M * (L * |s| * mass1 K) := by
    calc
      _ ≤ |deriv f (u (y + s*a)) - deriv f (u y)| +
          |deriv f (u y) - deriv f (smooth K u s y)| :=
        abs_sub_le _ _ _
      _ ≤ M * (L * (|s| * |a|)) + M * (L * |s| * mass1 K) := by
        rw [abs_sub_comm (deriv f (u y)) (deriv f (smooth K u s y))]
        exact add_le_add
          ((hm.2 _).trans (mul_le_mul_of_nonneg_left hshift hm.1))
          ((hm.2 _).trans (mul_le_mul_of_nonneg_left hsh hm.1))
  simp only [abs_mul]
  calc
    _ ≤ |K a| * L *
        (M * (L * (|s| * |a|)) + M * (L * |s| * mass1 K)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
        hdiff (abs_nonneg _) (mul_nonneg (abs_nonneg _) hl.1.le)
    _ = M * L^2 * |s| * (|K a| * |a| + mass1 K * |K a|) := by ring

theorem gradient_bound {K u f : ℝ → ℝ} {L M : ℝ} (s y : ℝ)
    (hk : Moments K) (hu : ContDiff ℝ 1 u) (hl : boundedSpeed u L)
    (hf : ContDiff ℝ 1 f) (hm : majorant f (u y) M)
    (hd : ∀ x, |deriv u x| ≤ L)
    (hsh : |smooth K u s y - u y| ≤ L * |s| * mass1 K) :
    |grad K u f s y| ≤ M*L^2*mass1 K*(1+mass0 K)*|s| := by
  let c : ℝ := deriv f (smooth K u s y)
  let H : ℝ → ℝ := fun a => K a * deriv u (y + s*a)
  let G : ℝ → ℝ := fun a =>
    K a * (deriv u (y + s*a) * deriv f (u (y + s*a)))
  let D : ℝ → ℝ := fun a =>
    H a * (deriv f (u (y + s*a)) - c)
  let B : ℝ → ℝ := fun a =>
    M * L^2 * |s| * (|K a * a| + mass1 K * |K a|)
  have h0 : MeasureTheory.Integrable (fun a => |K a|) := by
    simpa only [Real.norm_eq_abs] using hk.int0.norm
  have h1 : MeasureTheory.Integrable (fun a => |K a * a|) := by
    simpa only [Real.norm_eq_abs] using hk.int1.norm
  have hB : MeasureTheory.Integrable B :=
    (h1.add (h0.const_mul (mass1 K))).const_mul (M * L^2 * |s|)
  have ht : Continuous (fun a : ℝ => y + s*a) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hHcont : Continuous H :=
    hk.cont.mul ((hu.continuous_deriv le_rfl).comp ht)
  have hH : MeasureTheory.Integrable H := by
    refine (h0.const_mul L).mono' hHcont.aestronglyMeasurable ?_
    filter_upwards with a
    change ‖K a * deriv u (y + s*a)‖ ≤ L * |K a|
    rw [Real.norm_eq_abs, abs_mul, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)
  have hDcont : Continuous D :=
    hHcont.mul (((hf.continuous_deriv le_rfl).comp
      (hu.continuous.comp ht)).sub
        (continuous_const : Continuous (fun _ : ℝ => c)))
  have hbound : ∀ a, ‖D a‖ ≤ B a := by
    intro a
    rw [Real.norm_eq_abs]
    exact grad_integrand_bound s y a hl hm hd hsh
  have hD : MeasureTheory.Integrable D :=
    hB.mono' hDcont.aestronglyMeasurable (Eventually.of_forall hbound)
  have hC : MeasureTheory.Integrable (fun a => c * H a) :=
    hH.const_mul c
  have hid : ∀ a, G a - c * H a = D a := by
    intro a
    dsimp only [G, D, H]
    ring
  have hG : MeasureTheory.Integrable G := by
    refine (hD.add hC).congr ?_
    filter_upwards with a
    change D a + c * H a = G a
    rw [← hid a, sub_add_cancel]
  have hgrad : grad K u f s y = ∫ a, D a := by
    change (∫ a, G a) - c * (∫ a, H a) = ∫ a, D a
    rw [← integral_const_mul, ← integral_sub hG hC]
    exact integral_congr_ae (Eventually.of_forall hid)
  calc
    |grad K u f s y| = ‖∫ a, D a‖ := by
      rw [hgrad, Real.norm_eq_abs]
    _ ≤ ∫ a, ‖D a‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ a, B a := integral_mono hD.norm hB hbound
    _ = M*L^2*mass1 K*(1+mass0 K)*|s| := by
      dsimp only [B]
      rw [integral_const_mul, integral_add h1 (h0.const_mul (mass1 K)),
        integral_const_mul]
      unfold mass1 mass0
      ring

end TwistBand
