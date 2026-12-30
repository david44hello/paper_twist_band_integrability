-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

private lemma norm_exp_frequency (n : ℤ) (z : ℂ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ =
      Real.exp (-((n : ℝ) * z.im)) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private lemma unit_disk_bound {F : ℂ → ℂ} {R : ℝ}
    (hF : Differentiable ℂ F)
    (hb : ∀ u : ℂ, ‖u‖ = 1 → ‖F u‖ ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖F w‖ ≤ R := by
  have hd : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) 1) :=
    ⟨hF.differentiableOn, hF.continuous.continuousOn⟩
  have hfront : ∀ u ∈ frontier (Metric.ball (0 : ℂ) 1), ‖F u‖ ≤ R := by
    rw [frontier_ball _ one_ne_zero]
    intro u hu
    apply hb u
    simpa [Metric.mem_sphere] using hu
  have hmem : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    simpa [Metric.mem_closedBall] using hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0 : ℂ) 1) (f := F) (C := R) (z := w)
    (hU := Metric.isBounded_ball) (hd := hd) (hC := hfront) (hz := hmem)

private lemma unit_circle_exp (u : ℂ) (hu : ‖u‖ = 1) :
    Complex.exp (Complex.I * (u.arg : ℂ)) = u := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have he : Complex.I * (u.arg : ℂ) = Complex.log u := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im, hu]
  rw [he, Complex.exp_log hu0]

private lemma shifted_frequency (N n : ℤ) (hn : 0 ≤ N + n) (y : ℂ) :
    Complex.exp (Complex.I * y) ^ (N + n).toNat =
      Complex.exp (Complex.I * (N : ℂ) * y) *
        Complex.exp (Complex.I * (n : ℂ) * y) := by
  have hc : ((N + n).toNat : ℂ) = (N : ℂ) + (n : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_add]
  rw [← Complex.exp_nat_mul, hc, ← Complex.exp_add]
  congr 1
  ring

private lemma trig_growth_upper {s R : ℝ} (hs : 0 < s) (hr : 0 ≤ R)
    {p : ℂ → ℂ} (S : Finset ℤ) (a : ℤ → ℂ) (k : ℤ → ℤ)
    (hdeg : ∀ n ∈ S, |(k n : ℝ)| * s ≤ 1)
    (hp : ∀ y : ℂ, p y =
      ∑ n ∈ S, a n * Complex.exp (Complex.I * (k n : ℂ) * y))
    (hb : ∀ x : ℝ, ‖p x‖ ≤ R) (z : ℂ) (hz : 0 ≤ z.im) :
    ‖p z‖ ≤ R * Real.exp (z.im / s) := by
  let N : ℤ := ⌊(1 : ℝ) / s⌋
  have hN : (N : ℝ) ≤ 1 / s := Int.floor_le _
  have hshift : ∀ n ∈ S, 0 ≤ N + k n := by
    intro n hn
    have hlow : -(k n) ≤ N := by
      apply Int.le_floor.mpr
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans ((le_div_iff₀ hs).mpr (hdeg n hn))
    omega
  let F : ℂ → ℂ := fun w =>
    ∑ n ∈ S, a n * w ^ (N + k n).toNat
  have hF : Differentiable ℂ F := by
    unfold F
    fun_prop
  have hrepr (y : ℂ) :
      F (Complex.exp (Complex.I * y)) =
        Complex.exp (Complex.I * (N : ℂ) * y) * p y := by
    unfold F
    rw [hp y, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [shifted_frequency N (k n) (hshift n hn) y]
    ring
  have hcircle : ∀ u : ℂ, ‖u‖ = 1 → ‖F u‖ ≤ R := by
    intro u hu
    rw [← unit_circle_exp u hu, hrepr, norm_mul, norm_exp_frequency]
    simpa only [Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, one_mul]
      using hb u.arg
  have hunit : ‖Complex.exp (Complex.I * z)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    simpa [Complex.mul_re] using hz
  have hbound := unit_disk_bound hF hcircle hunit
  rw [hrepr, norm_mul, norm_exp_frequency] at hbound
  have hexp : (N : ℝ) * z.im ≤ z.im / s := by
    calc
      (N : ℝ) * z.im ≤ (1 / s) * z.im :=
        mul_le_mul_of_nonneg_right hN hz
      _ = z.im / s := by ring
  calc
    ‖p z‖ = Real.exp ((N : ℝ) * z.im) *
        (Real.exp (-((N : ℝ) * z.im)) * ‖p z‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((N : ℝ) * z.im) * R :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = R * Real.exp ((N : ℝ) * z.im) := mul_comm _ _
    _ ≤ R * Real.exp (z.im / s) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hr

theorem trig_growth {s R : ℝ} (hs : 0 < s) (hr : 0 ≤ R) {p : ℂ → ℂ}
    (ht : trig s 1 p) (hb : ∀ x : ℝ, ‖p x‖ ≤ R) (z : ℂ) :
    ‖p z‖ ≤ R * Real.exp (|z.im| / s) := by
  obtain ⟨S, a, hdeg, hp⟩ := ht
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact trig_growth_upper hs hr S a (fun n => n) hdeg hp hb z hz
  · have hdeg' : ∀ n ∈ S, |((-n : ℤ) : ℝ)| * s ≤ 1 := by
      intro n hn
      simpa only [Int.cast_neg, abs_neg] using hdeg n hn
    have hp' : ∀ y : ℂ, p (-y) =
        ∑ n ∈ S, a n * Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * y) := by
      intro y
      rw [hp (-y)]
      refine Finset.sum_congr rfl ?_
      intro n hn
      simp only [Int.cast_neg, mul_neg, neg_mul]
    have hb' : ∀ x : ℝ, ‖p (-(x : ℂ))‖ ≤ R := by
      intro x
      simpa only [Complex.ofReal_neg] using hb (-x)
    have hz' : 0 ≤ (-z).im := by
      rw [Complex.neg_im]
      exact neg_nonneg.mpr hz
    have h := trig_growth_upper hs hr (p := fun y => p (-y))
      S a (fun n => -n) hdeg' hp' hb' (-z) hz'
    simpa only [neg_neg, Complex.neg_im, abs_of_nonpos hz] using h

end TwistBand
