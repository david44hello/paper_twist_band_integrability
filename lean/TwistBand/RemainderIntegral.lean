-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem tame_product (x y t : ℝ) (ht : 0 < t) :
    |x * y| ≤ x ^ 2 / t + t * y ^ 2 := by
  rw [abs_mul, ← sub_le_iff_le_add, le_div_iff₀ ht]
  have h := sq_nonneg (|x| - t * |y|)
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
  nlinarith only [h, sq_nonneg x, sq_nonneg (t * y)]

private theorem tame_power (x t : ℝ) (ht : 0 < t) :
    |x| ^ (3/2 : ℝ) ≤ x ^ 2 / t + t ^ 3 := by
  have hpow : |x| ^ (3/2 : ℝ) = Real.sqrt |x| ^ 3 := by
    rw [show (3/2 : ℝ) = (1/2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul (abs_nonneg x), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hpow]
  rcases le_total (Real.sqrt |x|) t with h | h
  · exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 3).trans
      (le_add_of_nonneg_left (div_nonneg (sq_nonneg x) ht.le))
  · refine le_trans ?_ (le_add_of_nonneg_right (pow_nonneg ht.le 3))
    apply (le_div_iff₀ ht).2
    calc
      Real.sqrt |x| ^ 3 * t ≤ Real.sqrt |x| ^ 3 * Real.sqrt |x| :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (Real.sqrt |x| ^ 2) ^ 2 := by ring
      _ = x ^ 2 := by rw [Real.sq_sqrt (abs_nonneg x), sq_abs]

private theorem tame_shift_square {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f period) (α : ℝ) :
    (∫ y in (0:ℝ)..period, f (y-α) ^ 2) =
      ∫ y in (0:ℝ)..period, f y ^ 2 := by
  let g : ℝ → ℝ := fun y => f y ^ 2
  have hg : Continuous g := hf.pow 2
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b => hg.intervalIntegrable a b
  have hper : (fun y => g (y + period)) = g := by
    funext y
    change f (y + period) ^ 2 = f y ^ 2
    rw [hp y]
  have htrans : (∫ y in period..(-α + period), g y) =
      ∫ y in (0:ℝ)..(-α), g y := by
    have haux : (∫ y in (0:ℝ)..(-α), g (y + period)) =
        ∫ y in period..(-α + period), g y := by
      rw [intervalIntegral.integral_comp_add_right, zero_add]
    rw [hper] at haux
    exact haux.symm
  simp only [sub_eq_add_neg]
  change (∫ y in (0:ℝ)..period, g (y + -α)) =
    ∫ y in (0:ℝ)..period, g y
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period (-α)]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (-α)) (hi (-α) (-α + period))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (-α + period))
  rw [htrans] at h₂
  linarith only [h₁, h₂]

theorem tame_integral {D D' R : ℝ → ℝ} {B α : ℝ}
    (hd : Continuous D) (hd' : Continuous D') (hr : Continuous R)
    (hp : Function.Periodic D period) (hp' : Function.Periodic D' period)
    (hb : 0 < B)
    (he : ∀ y, |R y| ≤ B * (D y ^ 2 + D (y-α) ^ 2 +
      |D (y-α) * D' (y-α)| + |D (y-α)| ^ (3/2 : ℝ))) :
    ∀ t : ℝ, 0 < t →
    (∫ y in (0:ℝ)..period, |R y|) ≤ B *
      ((2 + 2/t) * (∫ y in (0:ℝ)..period, D y ^ 2) +
       t * (∫ y in (0:ℝ)..period, D' y ^ 2) + period*t^3) := by
  intro t ht
  let G : ℝ → ℝ := fun y => D (y - α) ^ 2
  let H : ℝ → ℝ := fun y => D' (y - α) ^ 2
  have hs : Continuous (fun y : ℝ => y - α) :=
    continuous_id.sub continuous_const
  have hD : Continuous (fun y => D y ^ 2) := hd.pow 2
  have hG : Continuous G := (hd.comp hs).pow 2
  have hH : Continuous H := (hd'.comp hs).pow 2
  have h₁ : Continuous (fun y => (1 + 2/t) * G y) :=
    continuous_const.mul hG
  have h₂ : Continuous (fun y => t * H y) :=
    continuous_const.mul hH
  have h₃ : Continuous (fun _ : ℝ => t ^ 3) := continuous_const
  have hD₁ : Continuous (fun y => D y ^ 2 + (1 + 2/t) * G y) :=
    hD.add h₁
  have hD₁₂ : Continuous (fun y =>
      D y ^ 2 + (1 + 2/t) * G y + t * H y) :=
    hD₁.add h₂
  have hsum : Continuous (fun y =>
      D y ^ 2 + (1 + 2/t) * G y + t * H y + t ^ 3) :=
    hD₁₂.add h₃
  have hGI : (∫ y in (0:ℝ)..period, G y) =
      ∫ y in (0:ℝ)..period, D y ^ 2 :=
    tame_shift_square hd hp α
  have hHI : (∫ y in (0:ℝ)..period, H y) =
      ∫ y in (0:ℝ)..period, D' y ^ 2 :=
    tame_shift_square hd' hp' α
  have hperiod : 0 ≤ period := by
    unfold period
    positivity
  calc
    (∫ y in (0:ℝ)..period, |R y|) ≤
        ∫ y in (0:ℝ)..period,
          B * (D y ^ 2 + (1 + 2/t) * G y + t * H y + t ^ 3) := by
      refine intervalIntegral.integral_mono_on hperiod
        (hr.abs.intervalIntegrable _ _)
        ((continuous_const.mul hsum).intervalIntegrable _ _) ?_
      intro y _
      refine (he y).trans (mul_le_mul_of_nonneg_left ?_ hb.le)
      calc
        D y ^ 2 + D (y-α) ^ 2 + |D (y-α) * D' (y-α)| +
            |D (y-α)| ^ (3/2 : ℝ) ≤
            D y ^ 2 + D (y-α) ^ 2 +
              (D (y-α) ^ 2 / t + t * D' (y-α) ^ 2) +
              (D (y-α) ^ 2 / t + t ^ 3) :=
          add_le_add
            (add_le_add le_rfl (tame_product (D (y-α)) (D' (y-α)) t ht))
            (tame_power (D (y-α)) t ht)
        _ = D y ^ 2 + (1 + 2/t) * G y + t * H y + t ^ 3 := by
          dsimp only [G, H]
          ring
    _ = B * ((2 + 2/t) * (∫ y in (0:ℝ)..period, D y ^ 2) +
          t * (∫ y in (0:ℝ)..period, D' y ^ 2) + period*t^3) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (hD₁₂.intervalIntegrable _ _)
          (h₃.intervalIntegrable _ _),
        intervalIntegral.integral_add
          (hD₁.intervalIntegrable _ _)
          (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_add
          (hD.intervalIntegrable _ _)
          (h₁.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        hGI, hHI]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

end TwistBand
