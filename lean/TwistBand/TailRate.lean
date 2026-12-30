-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

private lemma tail_width_lower {s : ℝ} (hs : 0 < s)
    (hs4 : s < Real.exp (-4)) :
    2 * s ≤ width s := by
  have hlog : Real.log s ≤ -4 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hs]
    exact hs4.le
  rw [width, one_div, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left hlog hs.le]

private lemma tail_denominator_lower {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hw : 2 * s ≤ width s) :
    s / 2 ≤ 1 - Real.exp (-(width s - s)) := by
  have hmono : Real.exp (-(width s - s)) ≤ Real.exp (-s) := by
    apply Real.exp_le_exp.mpr
    linarith
  have he : Real.exp (-s) ≤ 1 / (s + 1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (Real.add_one_le_exp s)
  have hfrac : 1 / (s + 1) ≤ 1 - s / 2 := by
    rw [div_le_iff₀ (by linarith : 0 < s + 1)]
    nlinarith [mul_le_mul_of_nonneg_left hs1.le hs.le]
  linarith

private lemma tail_numerator_exp {s : ℝ} (hs : 0 < s) :
    Real.exp (-(width s - s) * (16 / s)) =
      Real.exp 16 * s ^ 8 := by
  have h : -(width s - s) * (16 / s) =
      16 + ((8 : ℕ) : ℝ) * Real.log s := by
    rw [width, one_div, Real.log_inv]
    push_cast
    field_simp <;> ring
  rw [h, Real.exp_add, Real.exp_nat_mul, Real.exp_log hs]

private lemma tail_rate_bound (M : ℝ) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hs4 : s < Real.exp (-4)) :
    |(2 * (M / s) * Real.exp (-(width s - s) * (16 / s)) /
      (1 - Real.exp (-(width s - s)))) / s ^ 3| ≤
      4 * |M| * Real.exp 16 * s ^ 3 := by
  have hden := tail_denominator_lower hs hs1 (tail_width_lower hs hs4)
  have hd : 0 < 1 - Real.exp (-(width s - s)) := by
    linarith
  rw [tail_numerator_exp hs]
  simp only [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hd,
    abs_of_pos (Real.exp_pos 16), abs_of_pos (pow_pos hs 8),
    abs_of_pos (pow_pos hs 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 * (|M| / s) * (Real.exp 16 * s ^ 8) / (s / 2)) / s ^ 3 := by
      apply div_le_div_of_nonneg_right _ (pow_pos hs 3).le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 4 * |M| * Real.exp 16 * s ^ 3 := by
      field_simp <;> ring

theorem strip_tail_rate (M : ℝ) :
    Tendsto (fun s : ℝ => (2*(M/s)*Real.exp (-(width s-s)*(16/s)) /
      (1-Real.exp (-(width s-s)))) / s^3) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => 4 * |M| * Real.exp 16)
      (𝓝[>] 0) (𝓝 (4 * |M| * Real.exp 16)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun s : ℝ => 4 * |M| * Real.exp 16 * s ^ 3)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.mul (hid.pow 3)
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    self_mem_nhdsWithin
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    hid.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < Real.exp (-4) :=
    hid.eventually (gt_mem_nhds (Real.exp_pos (-4)))
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      4 * |M| * Real.exp 16 * s ^ 3 < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hpos, h1, h4, hsmall] with s hs hs1 hs4 hεs
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (tail_rate_bound M hs hs1 hs4) hεs

end TwistBand
