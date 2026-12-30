-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row

private lemma projected_real_mem {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (x : ℂ) ∈ strip s := by
  change |(x : ℂ).im| ≤ s
  simpa using hs.le

private lemma projected_axis_continuous {s : ℝ} (hs : 0 < s)
    {F : ℂ → ℂ} (hf : StripFunction s F) :
    Continuous (fun x : ℝ => F (x : ℂ)) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  exact (hf.1 _ (projected_real_mem hs x)).continuousAt.comp
    Complex.continuous_ofReal.continuousAt

private lemma projected_shift_integral (f : ℝ → ℂ) (hc : Continuous f)
    (hp : Function.Periodic f period) (a : ℝ) :
    (∫ x in (0 : ℝ)..period, f (x + a)) =
      ∫ x in (0 : ℝ)..period, f x := by
  have hfun : (fun x : ℝ => f (x + period)) = f := funext hp
  have htail :
      (∫ x in period..(a + period), f x) =
        ∫ x in (0 : ℝ)..a, f x := by
    calc
      _ = ∫ x in (0 : ℝ)..a, f (x + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = _ := by rw [hfun]
  have hadd :
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..(a + period), f x) =
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in (0 : ℝ)..period, f x) := by
    calc
      _ = ∫ x in (0 : ℝ)..(a + period), f x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a + period))
      _ = (∫ x in (0 : ℝ)..period, f x) +
          (∫ x in period..(a + period), f x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 period)
          (hc.intervalIntegrable period (a + period))).symm
      _ = _ := by rw [htail, add_comm]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period a]
  exact add_left_cancel hadd

private lemma projected_remainder_mean {s : ℝ} (hs : 0 < s)
    {U V E : ℂ → ℂ} (hu : StripFunction s U) (hv : StripFunction s V)
    (hm : MeanZero E) (α : ℝ)
    (hid : ∀ y ∈ strip s, E y = backward U α y + V y) :
    MeanZero V := by
  let f : ℝ → ℂ := fun x => U (x : ℂ)
  have hc : Continuous f := projected_axis_continuous hs hu
  have hper : Function.Periodic f period := by
    intro x
    simp only [f, Complex.ofReal_add, hu.2.1 (x : ℂ)]
  have hshift : Continuous (fun x : ℝ => f (x + -α)) :=
    hc.comp (show Continuous (fun x : ℝ => x + -α) from
      continuous_id.add continuous_const)
  have hdiff : Continuous (fun x : ℝ => f x - f (x + -α)) :=
    hc.sub hshift
  have hvcont : Continuous (fun x : ℝ => V (x : ℂ)) :=
    projected_axis_continuous hs hv
  have haxis : (fun x : ℝ => E (x : ℂ)) =
      fun x : ℝ => (f x - f (x + -α)) + V (x : ℂ) := by
    funext x
    simp only [f, ← sub_eq_add_neg, Complex.ofReal_sub]
    exact hid (x : ℂ) (projected_real_mem hs x)
  unfold MeanZero at hm ⊢
  rw [haxis,
    intervalIntegral.integral_add (hdiff.intervalIntegrable 0 period)
      (hvcont.intervalIntegrable 0 period),
    intervalIntegral.integral_sub (hc.intervalIntegrable 0 period)
      (hshift.intervalIntegrable 0 period),
    projected_shift_integral f hc hper (-α), sub_self, zero_add] at hm
  exact hm

theorem projected_pair {s C : ℝ} {S : (ℝ → ℝ) → ℂ → ℂ}
    (hs : 0 < s) (hC : 0 < C) (hp : Projector s C S)
    {A R : ℝ → ℝ} (ha : admissibleInput A) (hr : admissibleInput R)
    (α : ℝ) (E : ℂ → ℂ) (he : StripFunction s E) (hm : MeanZero E)
    (ht : ∀ x : ℝ, trace E x = bwd A α x + R x) :
    let U := fun y => S A y - Complex.ofReal (traceMean A)
    let V := fun y => S R y + (E y - S (trace E) y)
    StripFunction s U ∧ StripFunction s V ∧ MeanZero U ∧ MeanZero V ∧
      ∀ y ∈ strip s, E y = backward U α y + V y := by
  let U : ℂ → ℂ := fun y => S A y - Complex.ofReal (traceMean A)
  let V : ℂ → ℂ := fun y => S R y + (E y - S (trace E) y)
  have hb : admissibleInput (bwd A α) := by
    constructor
    · exact ha.1.sub (ha.1.comp
        (show Continuous (fun x : ℝ => x - α) from
          continuous_id.sub continuous_const))
    · intro x
      unfold bwd
      rw [ha.2 x, show x + period - α = x - α + period by ring,
        ha.2 (x - α)]
  have ht' : trace E = fun x => bwd A α x + R x := funext ht
  have hadm : admissibleInput (trace E) := by
    rw [ht']
    refine ⟨hb.1.add hr.1, ?_⟩
    intro x
    simp only [hb.2 x, hr.2 x]
  have hproj : S (trace E) = fun y => backward (S A) α y + S R y := by
    rw [ht', hp.add _ _ hb hr, hp.diff A ha α]
  have hSA := hp.stripFn A ha
  have hSR := hp.stripFn R hr
  have hST := hp.stripFn (trace E) hadm
  have hu : StripFunction s U := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hc : AnalyticAt ℂ (fun _ : ℂ => Complex.ofReal (traceMean A)) y :=
        analyticAt_const
      exact (hSA.1 y hy).sub hc
    · intro y
      simp only [U, hSA.2.1 y]
    · intro y hy
      simp [U, hSA.2.2 y hy]
  have hv : StripFunction s V := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      exact (hSR.1 y hy).add ((he.1 y hy).sub (hST.1 y hy))
    · intro y
      simp only [V, hSR.2.1 y, he.2.1 y, hST.2.1 y]
    · intro y hy
      simp only [V, hSR.2.2 y hy, he.2.2 y hy, hST.2.2 y hy,
        map_add, map_sub]
  have hid : ∀ y ∈ strip s, E y = backward U α y + V y := by
    intro y _
    simp only [U, V, hproj, backward]
    ring
  have hmu : MeanZero U := by
    have hc := projected_axis_continuous hs hSA
    have hk : Continuous (fun _ : ℝ => Complex.ofReal (traceMean A)) :=
      continuous_const
    have hp0 : 0 < period := by
      unfold period
      positivity
    have hpne : (period : ℂ) ≠ 0 := by
      exact_mod_cast hp0.ne'
    unfold MeanZero
    dsimp only [U]
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 period)
          (hk.intervalIntegrable 0 period),
        hp.mean A ha, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, traceMean, Complex.ofReal_div]
    rw [mul_comm, div_mul_cancel₀ _ hpne, sub_self]
  have hmv : MeanZero V :=
    projected_remainder_mean hs hu hv hm α hid
  exact ⟨hu, hv, hmu, hmv, hid⟩

end TwistBand
