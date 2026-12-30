-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Region

private theorem integrate_width_bounds (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) (L A B U : ℝ)
    (h : ∀ t, L ≤ A * w t ∧ B * w t ≤ U) :
    (b - a) * L ≤ A * area w a b ∧
      B * area w a b ≤ (b - a) * U := by
  have hl : (∫ _t in a..b, L) ≤ ∫ t in a..b, A * w t := by
    exact intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable a b)
      ((continuous_const.mul hw).intervalIntegrable a b)
      (fun t _ => (h t).1)
  have hu : (∫ t in a..b, B * w t) ≤ ∫ _t in a..b, U := by
    exact intervalIntegral.integral_mono_on hab
      ((continuous_const.mul hw).intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b)
      (fun t _ => (h t).2)
  simpa only [area, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] using And.intro hl hu

theorem length_of_width (w : ℝ → ℝ) (hw : Continuous w)
    (hp : Function.Periodic w period) (hpos : ∀ x, 0 < w x)
    (C : ℝ) (hc : 0 < C) (hcomp : ∀ x y, w x ≤ C*w y) :
    normLength w 0 = 0 ∧ Lift (normLength w) ∧
    (∀ x y, x ≤ y → (1/C)*(y-x) ≤ normLength w y - normLength w x ∧
       normLength w y - normLength w x ≤ C*(y-x)) ∧
    ∀ x y u v : ℝ, area w x y ≤ area w u v →
      normLength w y - normLength w x ≤ normLength w v - normLength w u := by
  have hper : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hmean (t : ℝ) :
      area w 0 period ≤ (period * C) * w t ∧
        period * w t ≤ C * area w 0 period := by
    have h := integrate_width_bounds w hw hper.le (w t) C 1 (C * w t)
      (fun s => ⟨hcomp t s, by simpa only [one_mul] using hcomp s t⟩)
    rw [sub_zero, one_mul] at h
    rw [mul_assoc period C]
    exact ⟨h.2, h.1⟩
  have hden : 0 < area w 0 period := by
    by_contra! h
    have hle := (hmean 0).2.trans (mul_nonpos_of_nonneg_of_nonpos hc.le h)
    exact (not_lt_of_ge hle) (mul_pos hper (hpos 0))
  have hadd (x y : ℝ) :
      area w 0 x + area w x y = area w 0 y := by
    unfold area
    exact intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable 0 x) (hw.intervalIntegrable x y)
  have hdiff (x y : ℝ) :
      normLength w y - normLength w x =
        period * area w x y / area w 0 period := by
    change period * area w 0 y / area w 0 period -
      period * area w 0 x / area w 0 period = _
    rw [← hadd x y]
    ring
  have hshift (y : ℝ) :
      area w period (y + period) = area w 0 y := by
    unfold area
    have heq : (fun t : ℝ => w (t + period)) = w := funext hp
    calc
      _ = ∫ t in (0 : ℝ)..y, w (t + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = _ := by rw [heq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [normLength]
  · intro y
    change period * area w 0 (y + period) / area w 0 period =
      period * area w 0 y / area w 0 period + period
    rw [← hadd period (y + period), hshift y, mul_add, add_div,
      mul_div_assoc, div_self hden.ne', mul_one, add_comm]
  · intro x y hxy
    obtain ⟨hl, hu⟩ := integrate_width_bounds w hw hxy
      (area w 0 period) (period * C) period (C * area w 0 period) hmean
    rw [hdiff x y]
    constructor
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hc hden]
      exact hl.trans_eq (by ring)
    · rw [div_le_iff₀ hden]
      exact hu.trans_eq (by ring)
  · intro x y u v harea
    rw [hdiff x y, hdiff u v]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left harea hper.le) hden.le

end TwistBand
