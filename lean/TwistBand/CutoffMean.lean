-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem cutoff_decomposition (E cutA cutR cutE : ℂ → ℂ) (t c : ℂ)
    (he : ∀ y, cutE y = backward cutA t y + cutR y) :
    ∀ y, E y = backward (fun z => cutA z - c) t y + (cutR y + (E y - cutE y)) := by
  intro y
  rw [he y]
  unfold backward
  ring

theorem subtract_mean (A : ℂ → ℂ) (h : Continuous (fun y : ℝ => A y)) :
    MeanZero (fun y => A y - ((∫ x in (0:ℝ)..period, A x) / (period : ℂ))) := by
  let m : ℂ := (∫ x in (0:ℝ)..period, A x) / (period : ℂ)
  have hm : Continuous (fun _ : ℝ => m) := continuous_const
  have hp : period ≠ 0 := by
    unfold period
    positivity
  have hp' : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp
  change (∫ x in (0:ℝ)..period, A x - m) = 0
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_comm (period : ℂ)]
  unfold m
  rw [div_mul_cancel₀ _ hp', sub_self]

theorem zero_euler_mean_of_periodic_action (E G : ℂ → ℂ) (t : ℝ)
    (hG : Function.Periodic G (period : ℂ))
    (R : ℂ → ℂ) (hR : Function.Periodic R (period : ℂ))
    (he : ∀ y : ℝ, HasDerivAt (fun x : ℝ => G x) (E y + backward R t y) y)
    (hc : Continuous (fun x : ℝ => E x))
    (hr : Continuous (fun x : ℝ => R x)) :
    MeanZero E := by
  let r : ℝ → ℂ := fun x => R x
  have hr' : Continuous r := hr
  have hper : Function.Periodic r period := by
    intro x
    simpa only [r, Complex.ofReal_add] using hR (x : ℂ)
  have hs : Continuous (fun x : ℝ => r (x - t)) :=
    hr'.comp (show Continuous (fun x : ℝ => x - t) from
      continuous_id.sub continuous_const)
  have hshift : (∫ x in (0:ℝ)..period, r (x - t)) =
      ∫ x in (0:ℝ)..period, r x := by
    rw [intervalIntegral.integral_comp_sub_right]
    simpa only [sub_eq_add_neg, zero_add, add_zero, add_comm] using
      hper.intervalIntegral_add_eq (-t) 0
  have hback : (∫ x in (0:ℝ)..period, r x - r (x - t)) = 0 := by
    rw [intervalIntegral.integral_sub (hr'.intervalIntegrable _ _)
      (hs.intervalIntegrable _ _), hshift, sub_self]
  have hd : ∀ y : ℝ,
      HasDerivAt (fun x : ℝ => G x) (E y + (r y - r (y - t))) y := by
    intro y
    simpa only [r, backward, Complex.ofReal_sub] using he y
  have hends : G (period : ℂ) = G ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero, zero_add] using hG 0
  have hbcont : Continuous (fun x : ℝ => r x - r (x - t)) :=
    hr'.sub hs
  have hmain : (∫ x in (0:ℝ)..period, E x + (r x - r (x - t))) =
      G (period : ℂ) - G ((0 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => G x) ?_ ?_
    · intro x _
      exact hd x
    · exact (hc.add hbcont).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hbcont.intervalIntegrable _ _), hback, add_zero, hends, sub_self] at hmain
  exact hmain

end TwistBand
