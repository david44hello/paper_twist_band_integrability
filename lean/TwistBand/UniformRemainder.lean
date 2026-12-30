-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.RowCauchy

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed

private lemma axis_mean_le {g : ℝ → ℝ} {B : ℝ}
    (hg : Continuous g) (hB : 0 ≤ B)
    (h2 : (∫ x in (0 : ℝ)..period, g x ^ 2) / period ≤ B ^ 2) :
    (∫ x in (0 : ℝ)..period, g x) / period ≤ B := by
  have ht : 0 < period := by
    unfold period
    positivity
  let m : ℝ := (∫ x in (0 : ℝ)..period, g x) / period
  have hm : (∫ x in (0 : ℝ)..period, g x) = m * period := by
    exact (div_mul_cancel₀ _ ht.ne').symm
  have hsqc : Continuous (fun x => g x ^ 2) := by
    fun_prop
  have hlinc : Continuous (fun x => 2 * m * g x) := by
    fun_prop
  have hsq : IntervalIntegrable (fun x => g x ^ 2) volume 0 period :=
    hsqc.intervalIntegrable _ _
  have hlin : IntervalIntegrable (fun x => 2 * m * g x) volume 0 period :=
    hlinc.intervalIntegrable _ _
  have hdiff : IntervalIntegrable
      (fun x => g x ^ 2 - 2 * m * g x) volume 0 period :=
    hsq.sub hlin
  have hc : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hvar : 0 ≤ (∫ x in (0 : ℝ)..period,
      g x ^ 2 - 2 * m * g x + m ^ 2) := by
    rw [intervalIntegral.integral_of_le ht.le]
    apply integral_nonneg
    intro x
    change (0 : ℝ) ≤ g x ^ 2 - 2 * m * g x + m ^ 2
    rw [show g x ^ 2 - 2 * m * g x + m ^ 2 = (g x - m) ^ 2 by ring]
    exact sq_nonneg _
  rw [intervalIntegral.integral_add hdiff hc,
      intervalIntegral.integral_sub hsq hlin,
      intervalIntegral.integral_const_mul, hm,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hvar
  have hmsq : m ^ 2 ≤ (∫ x in (0 : ℝ)..period, g x ^ 2) / period := by
    apply (le_div_iff₀ ht).2
    nlinarith only [hvar]
  change m ≤ B
  by_contra! h
  have hpos : 0 < (m - B) * (m + B) := by
    exact mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith only [hpos, hmsq.trans h2]

theorem axis_row_one_of_two {f : Fn} {r B : ℝ}
    (hf : AnalyticOnNhd ℂ f (strip r)) (hB : 0 ≤ B)
    (hb : rowBound 2 f r B) :
    rowBound 1 f r B := by
  intro v hv
  have hpath : Continuous (fun x : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hrow : Continuous (fun x : ℝ => f ((x : ℂ) + (v : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hx : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
      simpa [strip, Complex.mul_im] using hv
    exact (hf _ hx).continuousAt.comp (x := x) hpath.continuousAt
  simpa only [rowPower, pow_one] using
    (axis_mean_le hrow.norm hB (hb v hv))

private lemma axis_sup_of_row {f : Fn} {r B : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hf : StripFunction r f) (hb : rowBound 1 f r B) :
    supBound f 0 (10 * B / r) := by
  apply row_to_sup (r := 0) (d := r) hr hr1
  · simpa only [zero_add] using hf
  · simpa only [zero_add] using hb

theorem residual_on_axis {L : ComplexPlane → ℂ} {α r s e : ℝ} {V A R : Fn}
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (he : 0 < e)
    (hp : Fixed.Pair L α r s e V A R) :
    ∀ x : ℝ, ‖euler L V α x‖ ≤ (20*s^2+10*s^3)/r * e := by
  have hA1 : rowBound 1 A r (s^2 * e) :=
    axis_row_one_of_two hp.flux.1 (by positivity) hp.boundA
  have hA : supBound A 0 (10 * (s^2 * e) / r) :=
    axis_sup_of_row hr hr1 hp.flux hA1
  have hR : supBound R 0 (10 * (s^3 * e) / r) :=
    axis_sup_of_row hr hr1 hp.residue hp.boundR
  intro x
  have hx : (x : ℂ) ∈ strip r := by
    simpa [strip] using hr.le
  have hx0 : (x : ℂ) ∈ strip 0 := by
    simp [strip]
  have hxm : (x : ℂ) - (α : ℂ) ∈ strip 0 := by
    simp [strip]
  rw [hp.eqn _ hx, backward]
  calc
    _ ≤ ‖A (x : ℂ) - A ((x : ℂ) - (α : ℂ))‖ + ‖R (x : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ (‖A (x : ℂ)‖ + ‖A ((x : ℂ) - (α : ℂ))‖) + ‖R (x : ℂ)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (10 * (s^2 * e) / r + 10 * (s^2 * e) / r) +
        10 * (s^3 * e) / r :=
      add_le_add (add_le_add (hA _ hx0) (hA _ hxm)) (hR _ hx0)
    _ = (20*s^2+10*s^3)/r * e := by ring

end TwistBand
