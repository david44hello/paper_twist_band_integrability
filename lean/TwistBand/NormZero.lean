-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}

private lemma norm_axis_mem (hr : 0 ≤ r) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (x : ℝ) : ((x : ℂ), t) ∈ closedBox α r d := by
  refine ⟨?_, ht⟩
  change |(x : ℂ).im| ≤ r
  simpa using hr

private lemma norm_axis_cont {F : Trial} (hr : 0 ≤ r)
    (hf : Joint.Field α r d F) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    Continuous (fun x : ℝ => sectionAt F t (x : ℂ)) := by
  have hp : Continuous (fun x : ℝ => ((x : ℂ), t)) := by
    fun_prop
  exact hf.analytic.continuousOn.comp_continuous hp (norm_axis_mem hr ht)

private lemma norm_axis_ne (hr : 0 ≤ r) (hM : 1 ≤ M)
    (hh : good α r d M a) (ht : ‖t-(α:ℂ)‖ ≤ d) (x : ℝ) :
    sectionAt a t (x : ℂ) ≠ 0 := by
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hp : 0 < (sectionAt a t (x : ℂ)).re :=
    lt_of_lt_of_le (inv_pos.mpr hm) (hh _ (norm_axis_mem hr ht x)).1
  intro hx
  rw [hx] at hp
  simpa using hp

private lemma norm_axis_trace {f : Fn}
    (hf : Continuous (fun x : ℝ => f (x : ℂ))) :
    Phase.TraceInt f := by
  exact hf.intervalIntegrable 0 period

private lemma norm_mean_zero_of_phaseMean {f : Fn}
    (hf : Phase.phaseMean f = 0) : MeanZero f := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hpC : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne'
  simpa only [Phase.phaseMean, MeanZero, div_eq_mul_inv, mul_eq_zero,
    inv_eq_zero, hpC, or_false, false_or] using hf

theorem mean_zero (hr : 0 ≤ r) (ha : Joint.Field α r d a)
    (hA : Joint.Field α r d A) (hH : Joint.Field α r d H)
    (hM : 1 ≤ M) (hh : good α r d M a) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hpos : 0 < (Phase.phaseMean ((1:Fn)/(sectionAt a t))).re) :
    MeanZero (sectionAt (adjust a A H) t) := by
  have ca := norm_axis_cont hr ha ht
  have cA := norm_axis_cont hr hA ht
  have cH := norm_axis_cont hr hH ht
  have hne := norm_axis_ne hr hM hh ht
  have hnum : Phase.TraceInt ((sectionAt H t - sectionAt A t) / sectionAt a t) := by
    apply norm_axis_trace
    exact (cH.sub cA).div ca hne
  have hden : Phase.TraceInt ((1 : Fn) / sectionAt a t) := by
    apply norm_axis_trace
    have c1 : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    exact c1.div ca hne
  change MeanZero (Phase.divisionTarget (sectionAt a t) (sectionAt A t) (sectionAt H t))
  apply norm_mean_zero_of_phaseMean
  exact Phase.divisionTarget_mean_zero_of_re
    (sectionAt a t) (sectionAt A t) (sectionAt H t) hnum hden hpos

end Normalize

end TwistBand
