-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.UniformEdges
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}

private lemma integral_periodic_sub {f : ℝ → ℂ}
    (hc : Continuous f) (hp : Function.Periodic f period) (a : ℝ) :
    (∫ y in (0 : ℝ)..period, f (y - a)) =
      ∫ y in (0 : ℝ)..period, f y := by
  have hi (u v : ℝ) : IntervalIntegrable f volume u v :=
    hc.intervalIntegrable u v
  have hpiece : (∫ y in (0 : ℝ)..(-a), f y) =
      ∫ y in period..(period + -a), f y := by
    calc
      _ = ∫ y in (0 : ℝ)..(-a), f (y + period) := by
        simp only [show ∀ y : ℝ, f (y + period) = f y from hp]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right, zero_add,
          add_comm (-a) period]
  have h := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (-a)) (hi (-a) (period + -a))).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (hi 0 period) (hi period (period + -a))).symm
  rw [hpiece, add_comm] at h
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  exact add_right_cancel h

open Spectral in
private lemma wave_neg_period (n : ℤ) :
    wave (-(n : ℝ)) period = 1 := by
  unfold wave
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-n, ?_⟩
  unfold period
  push_cast
  ring

open Spectral in
private lemma wave_neg_resonance {n : ℤ} {a : ℝ}
    (hn : wave n a = 1) (y : ℝ) :
    wave (-(n : ℝ)) (y - a : ℝ) = wave (-(n : ℝ)) y := by
  calc
    _ = wave (-(n : ℝ)) y * wave n a := by
      unfold wave
      rw [← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_neg]
      apply congrArg Complex.exp
      ring
    _ = _ := by rw [hn, mul_one]

open Spectral in
theorem coeff_backward_zero {n : ℤ} {a : ℝ} (hn : wave n a = 1)
    {g : ℝ → ℂ} (hc : Continuous g) (hp : Function.Periodic g period) :
    coefficient (fun y => g y - g (y-a)) n = 0 := by
  let f : ℝ → ℂ := fun y => g y * wave (-(n : ℝ)) y
  have hf : Continuous f := by
    unfold f wave
    fun_prop
  have hfp : Function.Periodic f period := by
    intro y
    have hw := wave_neg_period n
    dsimp only [f]
    rw [hp y, Complex.ofReal_add]
    unfold wave at hw ⊢
    rw [mul_add, Complex.exp_add, hw, mul_one]
  have hfa : Continuous (fun y : ℝ => f (y - a)) := by
    fun_prop
  have hsplit :
      (fun y : ℝ => (g y - g (y - a)) * wave (-(n : ℝ)) y) =
        (fun y : ℝ => f y - f (y - a)) := by
    funext y
    dsimp only [f]
    rw [wave_neg_resonance hn y, sub_mul]
  have hshift := integral_periodic_sub hf hfp a
  unfold coefficient
  rw [hsplit, intervalIntegral.integral_sub
    (hf.intervalIntegrable 0 period) (hfa.intervalIntegrable 0 period),
    hshift, sub_self, zero_div]

end Jet

end TwistBand
