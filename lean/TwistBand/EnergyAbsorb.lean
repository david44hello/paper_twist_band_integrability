-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem periodic_integral_shift (f : ℝ → ℝ) (t : ℝ)
    (hf : Continuous f) (hp : Function.Periodic f period) :
    (∫ x in (0 : ℝ)..period, f (x + t)) = ∫ x in (0 : ℝ)..period, f x := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable a b
  have haux : (∫ x in period..(t + period), f x) =
      ∫ x in (0 : ℝ)..t, f x := by
    calc
      (∫ x in period..(t + period), f x) =
          ∫ x in (0 : ℝ)..t, f (x + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = ∫ x in (0 : ℝ)..t, f x := by
        rw [show (fun x => f (x + period)) = f from funext (fun x => hp x)]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 t) (hi t (t + period))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (t + period))
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period t]
  linarith only [h₁, h₂, haux]

private theorem energy_young (m M x : ℝ) (hm : 0 < m) :
    M * |x| ≤ m / 4 * x ^ 2 + M ^ 2 / m := by
  have hs := sq_nonneg (m * |x| - 2 * M)
  rw [sub_sq, mul_pow, sq_abs] at hs
  have haux : M * |x| - m / 4 * x ^ 2 ≤ M ^ 2 / m := by
    rw [le_div_iff₀ hm]
    linarith only [hs]
  linarith only [haux]

theorem signed_energy (D E c : ℝ → ℝ) (t h m M : ℝ)
    (hd : Continuous D) (he : Continuous E) (hp : Function.Periodic D period)
    (hq : Function.Periodic E period)
    (hh : 0 < h) (hm : 0 < m) (hM : 0 < M)
    (hsmall : M * Real.sqrt h ≤ m/2)
    (hpos : ∀ y, D (y+t) - D y ≤ c y - m*h*(D y)^2 +
       M*(h*(1+|D y|) + h*Real.sqrt h*(D y)^2))
    (hneg : ∀ y, E (y+t) - E y ≥ c y + m*h*(E y)^2 -
       M*(h*(1+|E y|) + h*Real.sqrt h*(E y)^2)) :
    (∫ y in (0 : ℝ)..period, D y ^ 2 + E y ^ 2) ≤
      8 * period * (M + M^2/m) / m := by
  have herr (x : ℝ) :
      M * (h * (1 + |x|) + h * Real.sqrt h * x ^ 2) ≤
        h * (M + M ^ 2 / m) + 3 * (m * h / 4) * x ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left (energy_young m M x hm) hh.le
    have h₂ := mul_le_mul_of_nonneg_right hsmall
      (mul_nonneg hh.le (sq_nonneg x))
    linarith only [h₁, h₂]
  let F : ℝ → ℝ := fun y => D y - E y
  let G : ℝ → ℝ := fun y => D y ^ 2 + E y ^ 2
  let a : ℝ := m * h / 4
  let b : ℝ := 2 * h * (M + M ^ 2 / m)
  have hf : Continuous F := hd.sub he
  have hg : Continuous G := (hd.pow 2).add (he.pow 2)
  have hper : Function.Periodic F period := by
    intro y
    dsimp [F]
    rw [hp y, hq y]
  have hpoint (y : ℝ) : a * G y ≤ b + (F y - F (y + t)) := by
    dsimp [a, b, F, G]
    linarith only [hpos y, hneg y, herr (D y), herr (E y)]
  have hfi : IntervalIntegrable F volume 0 period :=
    hf.intervalIntegrable _ _
  have hfti : IntervalIntegrable (fun y => F (y + t)) volume 0 period := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hbi : IntervalIntegrable (fun _ : ℝ => b) volume 0 period :=
    continuous_const.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun y => a * G y) volume 0 period :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hperiod : (0 : ℝ) ≤ period := by
    unfold period
    positivity
  have hi : (∫ y in (0 : ℝ)..period, a * G y) ≤
      ∫ y in (0 : ℝ)..period, b + (F y - F (y + t)) := by
    exact intervalIntegral.integral_mono_on hperiod hgi
      (hbi.add (hfi.sub hfti)) (fun y _ => hpoint y)
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hbi (hfi.sub hfti),
      intervalIntegral.integral_sub hfi hfti,
      periodic_integral_shift F t hf hper] at hi
  simp only [sub_self, add_zero, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hi
  have ha : 0 < a := by
    dsimp [a]
    positivity
  change (∫ y in (0 : ℝ)..period, G y) ≤ _
  calc
    (∫ y in (0 : ℝ)..period, G y) ≤ period * b / a := by
      rw [le_div_iff₀ ha, mul_comm _ a]
      exact hi
    _ = 8 * period * (M + M ^ 2 / m) / m := by
      dsimp [a, b]
      field_simp <;> ring

end TwistBand
