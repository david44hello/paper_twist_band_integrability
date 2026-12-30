-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row

private lemma period_average_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ a * g x + b) :
    (∫ x in (0 : ℝ)..period, f x) / period ≤
      a * ((∫ x in (0 : ℝ)..period, g x) / period) + b := by
  have hp : 0 < period := by
    unfold period
    positivity
  have ha : Continuous (fun x => a * g x) := continuous_const.mul hg
  have hb : Continuous (fun _ : ℝ => b) := continuous_const
  have hm : (∫ x in (0 : ℝ)..period, f x) ≤
      ∫ x in (0 : ℝ)..period, a * g x + b :=
    intervalIntegral.integral_mono_on hp.le
      (hf.intervalIntegrable 0 period)
      ((ha.add hb).intervalIntegrable 0 period)
      (fun x _ => h x)
  rw [intervalIntegral.integral_add (ha.intervalIntegrable 0 period)
        (hb.intervalIntegrable 0 period),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  rw [div_le_iff₀ hp, add_mul, mul_assoc a,
      div_mul_cancel₀ _ hp.ne', mul_comm b period]
  exact hm

private lemma traceMean_sq_le {A : ℝ → ℝ} (hA : Continuous A) :
    (traceMean A) ^ 2 ≤ Row.sq A / period := by
  have h : (∫ x in (0 : ℝ)..period, 2 * traceMean A * A x) / period ≤
      1 * (Row.sq A / period) + (traceMean A) ^ 2 := by
    unfold Row.sq
    refine period_average_le (f := fun x => 2 * traceMean A * A x)
      (g := fun x => (A x) ^ 2) (a := 1) (b := (traceMean A) ^ 2)
      (continuous_const.mul hA) ?_ ?_
    · simp only [pow_two]
      exact hA.mul hA
    · intro x
      nlinarith only [sq_nonneg (A x - traceMean A)]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, one_mul] at h
  change 2 * traceMean A * traceMean A ≤
    Row.sq A / period + (traceMean A) ^ 2 at h
  nlinarith only [h]

private lemma horizontal_mem_strip {s v : ℝ} (hv : |v| ≤ s) (x : ℝ) :
    (x : ℂ) + (v : ℂ) * Complex.I ∈ strip s := by
  simpa [strip, Complex.mul_im] using hv

private lemma horizontal_continuous {s v : ℝ} {F : ℂ → ℂ}
    (hF : StripFunction s F) (hv : |v| ≤ s) :
    Continuous (fun x : ℝ => F ((x : ℂ) + (v : ℂ) * Complex.I)) := by
  let φ : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hc : Continuous φ := by
    unfold φ
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have h : ContinuousAt F (φ x) :=
    (hF.1 (φ x) (horizontal_mem_strip hv x)).continuousAt
  exact h.comp hc.continuousAt

private lemma strip_trace_admissible {s : ℝ} {F : ℂ → ℂ}
    (hs : 0 < s) (hF : StripFunction s F) :
    admissibleInput (trace F) := by
  constructor
  · have hc : Continuous (fun x : ℝ => F (x : ℂ)) := by
      simpa using horizontal_continuous hF (v := 0) (by simpa using hs.le)
    exact Complex.continuous_re.comp hc
  · intro x
    unfold trace
    rw [Complex.ofReal_add, hF.2.1 (x : ℂ)]

private lemma norm_sub_real_sq_le (z : ℂ) (m : ℝ) :
    ‖z - (m : ℂ)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * m ^ 2 := by
  have h : ‖z - (m : ℂ)‖ ≤ ‖z‖ + |m| := by
    simpa [Real.norm_eq_abs] using norm_sub_le z (m : ℂ)
  calc
    ‖z - (m : ℂ)‖ ^ 2 ≤ (‖z‖ + |m|) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_self_le_mul_self (norm_nonneg _) h
    _ ≤ 2 * ‖z‖ ^ 2 + 2 * m ^ 2 := by
      nlinarith only [sq_nonneg (‖z‖ - |m|), sq_abs m]

theorem projected_bounds {s C : ℝ} {S : (ℝ → ℝ) → ℂ → ℂ}
    (hs : 0 < s) (hC : 0 < C) (hp : Projector s C S)
    {A R : ℝ → ℝ} (ha : admissibleInput A) (hr : admissibleInput R)
    (E : ℂ → ℂ) (he : StripFunction s E)
    (b : ℝ) (hb : 0 ≤ b) (ht : ∀ z ∈ strip s, ‖E z - S (trace E) z‖ ≤ b) :
    let U := fun y => S A y - Complex.ofReal (traceMean A)
    let V := fun y => S R y + (E y - S (trace E) y)
    ∀ v : ℝ, |v| ≤ s →
      rowPower 2 U v ≤ (2*C + 2/period)*Row.sq A ∧
      rowPower 1 V v ≤ C*mass R + b := by
  intro U V v hv
  have hSA := horizontal_continuous (hp.stripFn A ha) hv
  have hSR := horizontal_continuous (hp.stripFn R hr) hv
  have hE := horizontal_continuous he hv
  have hSE := horizontal_continuous
    (hp.stripFn (trace E) (strip_trace_admissible hs he)) hv
  have hU : Continuous (fun x : ℝ => U ((x : ℂ) + (v : ℂ) * Complex.I)) :=
    hSA.sub (show Continuous (fun _ : ℝ => Complex.ofReal (traceMean A))
      from continuous_const)
  have hV : Continuous (fun x : ℝ => V ((x : ℂ) + (v : ℂ) * Complex.I)) :=
    hSR.add (hE.sub hSE)
  constructor
  · calc
      rowPower 2 U v ≤ 2 * rowPower 2 (S A) v + 2 * (traceMean A) ^ 2 := by
        unfold rowPower
        refine period_average_le ?_ ?_ ?_
        · simp only [pow_two]
          exact hU.norm.mul hU.norm
        · simp only [pow_two]
          exact hSA.norm.mul hSA.norm
        · intro x
          exact norm_sub_real_sq_le
            (S A ((x : ℂ) + (v : ℂ) * Complex.I)) (traceMean A)
      _ ≤ 2 * (C * Row.sq A) + 2 * (Row.sq A / period) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hp.sqBound A ha v hv) (by norm_num))
          (mul_le_mul_of_nonneg_left (traceMean_sq_le ha.1) (by norm_num))
      _ = (2*C + 2/period)*Row.sq A := by ring
  · calc
      rowPower 1 V v ≤ 1 * rowPower 1 (S R) v + b := by
        unfold rowPower
        refine period_average_le ?_ ?_ ?_
        · simpa only [pow_one] using hV.norm
        · simpa only [pow_one] using hSR.norm
        · intro x
          simp only [pow_one, one_mul]
          let z := (x : ℂ) + (v : ℂ) * Complex.I
          exact (norm_add_le (S R z) (E z - S (trace E) z)).trans
            (add_le_add le_rfl (ht z (horizontal_mem_strip hv x)))
      _ ≤ C*mass R + b := by
        rw [one_mul]
        exact add_le_add (hp.absBound R hr v hv) le_rfl

end TwistBand
