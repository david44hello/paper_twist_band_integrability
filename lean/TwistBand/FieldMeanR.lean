-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField
public import TwistBand.EulerStrip
public import TwistBand.EulerMean
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma field_section_diff {α r d : ℝ} {A : Trial}
    (hf : Field α r d A) {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d)
    {z : ℂ} (hz : |z.im| ≤ r) :
    DifferentiableAt ℂ (sectionAt A t) z := by
  have hp : (z,t) ∈ closedBox α r d := ⟨hz, ht⟩
  have hi : DifferentiableAt ℂ (fun w : ℂ => (w,t)) z := by
    fun_prop
  exact (hf.analytic (z,t) hp).differentiableAt.comp z hi

private lemma field_row_integrable {α r d : ℝ} {A : Trial}
    (hf : Field α r d A) {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d)
    (g : ℝ → ℂ) (hg : Continuous g) (hs : ∀ x, |(g x).im| ≤ r) :
    IntervalIntegrable (fun x : ℝ => sectionAt A t (g x)) volume 0 period := by
  have hc : Continuous (fun x : ℝ => sectionAt A t (g x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (field_section_diff hf ht (hs x)).continuousAt.comp hg.continuousAt
  exact hc.intervalIntegrable _ _

theorem defect_zero {L : ComplexPlane → ℂ} {α r d : ℝ} {V A R : Trial}
    (hd : 0 < d) (ha : d < r) (hf : Field α r d A) (hr : Field α r d R)
    (he : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → MeanZero (euler L (sectionAt V t) t))
    (heq : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∀ x : ℝ,
      euler L (sectionAt V t) t x = backward (sectionAt A t) t x + R x t) :
    ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → MeanZero (sectionAt R t) := by
  intro t ht
  have hr0 : 0 ≤ r := (hd.trans ha).le
  have htim : |t.im| ≤ r := by
    have hi := (Complex.abs_im_le_norm (t - (α : ℂ))).trans (ht.trans ha.le)
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hi
  have hneg : |(-t).im| ≤ r := by
    simpa only [Complex.neg_im, abs_neg] using htim
  have haxis : ∀ x : ℝ, |(x : ℂ).im| ≤ r := by
    intro x
    simpa only [Complex.ofReal_im, abs_zero] using hr0
  have hA : Phase.TraceInt (sectionAt A t) :=
    field_row_integrable hf ht (fun x : ℝ => (x : ℂ))
      Complex.continuous_ofReal haxis
  have hR : Phase.TraceInt (sectionAt R t) :=
    field_row_integrable hr ht (fun x : ℝ => (x : ℂ))
      Complex.continuous_ofReal haxis
  have hback : Phase.TraceInt (Phase.back t (sectionAt A t)) := by
    refine field_row_integrable hf ht (fun x : ℝ => (x : ℂ) - t)
      (Complex.continuous_ofReal.sub continuous_const) ?_
    intro x
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using htim
  have hdiff : DifferentiableOn ℂ (sectionAt A t)
      {w : ℂ | w.im ∈ uIcc 0 (-t).im} := by
    intro w hw
    change w.im ∈ uIcc 0 (-t).im at hw
    have hw' : |w.im| ≤ r := by
      apply abs_le.mpr
      constructor
      · exact (le_inf (neg_nonpos.mpr hr0) (abs_le.mp hneg).1).trans hw.1
      · exact hw.2.trans (sup_le hr0 (abs_le.mp hneg).2)
    exact (field_section_diff hf ht hw').differentiableWithinAt
  have hn := Phase.mean_nabla t (sectionAt A t) hA hback (hf.per t ht) hdiff
  have hni := Phase.traceInt_nabla t (sectionAt A t) hA hback
  have hsum :
      Phase.phaseMean (Phase.nabla t (sectionAt A t) + sectionAt R t) = 0 := by
    have hfun :
        (fun x : ℝ => (Phase.nabla t (sectionAt A t) + sectionAt R t) (x : ℂ)) =
        (fun x : ℝ => euler L (sectionAt V t) t (x : ℂ)) := by
      funext x
      exact (heq t ht x).symm
    have he0 := he t ht
    unfold MeanZero at he0
    unfold Phase.phaseMean
    rw [hfun, he0, mul_zero]
  rw [Phase.mean_add hni hR, hn, zero_add] at hsum
  have hp : (period : ℂ) ≠ 0 := by
    have hp' : 0 < period := by
      unfold period
      positivity
    exact Complex.ofReal_ne_zero.mpr hp'.ne'
  unfold Phase.phaseMean at hsum
  unfold MeanZero
  exact (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hp)

end Joint

end TwistBand
