-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NormFirst
public import TwistBand.NormShift
public import TwistBand.NormIntegral
public import TwistBand.NormAnalytic
public import TwistBand.NormLower
public import TwistBand.NormFields
public import TwistBand.NormSymmetry
public import TwistBand.JetFourier
public import TwistBand.ProjectInputL2
public import TwistBand.NormBalance

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}

private lemma difference_trace_integrable {g : Fn} (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (strip r)) :
    IntervalIntegrable (fun x : ℝ => g (x : ℂ)) volume 0 period := by
  have hc := continuous_row_parseval (v := 0) hg (by simpa using hr.le)
  have he : row g 0 = (fun x : ℝ => g (x : ℂ)) := by
    funext x
    simp [row]
  rw [he] at hc
  exact hc.intervalIntegrable _ _

private lemma difference_delta_analytic {w : Fn} {a : ℝ}
    (hw : AnalyticOnNhd ℂ w (strip r)) :
    AnalyticOnNhd ℂ (Phase.delta a w) (strip r) := by
  have hs : AnalyticOnNhd ℂ (fun z : ℂ => w (z + (a : ℂ))) (strip r) := by
    intro z hz
    let shift : ℂ → ℂ := fun y => y + (a : ℂ)
    have hz' : shift z ∈ strip r := by
      simpa [shift, strip] using hz
    have hi : AnalyticAt ℂ (fun y : ℂ => y) z := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => (a : ℂ)) z := analyticAt_const
    have ha : AnalyticAt ℂ shift z := hi.add hc
    have ho : AnalyticAt ℂ w (shift z) := hw (shift z) hz'
    change AnalyticAt ℂ (w ∘ shift) z
    exact ho.comp ha
  exact hs.sub hw

private lemma difference_delta_integral {w : Fn} {a : ℝ}
    (hr : 0 < r) (hw : AnalyticOnNhd ℂ w (strip r))
    (hp : Function.Periodic w (period : ℂ)) :
    (∫ x in (0 : ℝ)..period, Phase.delta a w (x : ℂ)) = 0 := by
  have hper : 0 < period := by
    unfold period
    positivity
  have hne : (period : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hper.ne'
  have ha : |(-(a : ℂ)).im| ≤ r := by
    simpa using hr.le
  have hback :
      (∫ x in (0 : ℝ)..period,
        w (x : ℂ) - w ((x : ℂ) + (a : ℂ))) / (period : ℂ) = 0 := by
    simpa [coefficient, wave, backward, sub_neg_eq_add] using
      (Jet.backward_transform (n := 0) (a := -(a : ℂ)) ha hw hp)
  have hzero := (div_eq_iff hne).mp hback
  apply neg_eq_zero.mp
  rw [← intervalIntegral.integral_neg]
  simpa [Phase.delta, neg_sub] using hzero

theorem difference_zero {w : Fn} {a : ℝ}
    (hr : 0 < r) (hw : StripFunction r w) {f : Fn}
    (hf : AnalyticOnNhd ℂ f (strip r)) (hp : Function.Periodic f (period:ℂ))
    (hm : MeanZero f) : MeanZero (f - Phase.delta a w) ∧
      AnalyticOnNhd ℂ (f - Phase.delta a w) (strip r) ∧
      Function.Periodic (f - Phase.delta a w) (period:ℂ) := by
  obtain ⟨hwa, hwp⟩ :
      AnalyticOnNhd ℂ w (strip r) ∧ Function.Periodic w (period : ℂ) := by
    rcases hw with ⟨h₁, h₂, h₃⟩
    constructor <;> assumption
  have hd := difference_delta_analytic (a := a) hwa
  have hd0 := difference_delta_integral (a := a) hr hwa hwp
  refine ⟨?_, hf.sub hd, ?_⟩
  · have hfi := difference_trace_integrable hr hf
    have hdi := difference_trace_integrable hr hd
    simpa only [MeanZero, Pi.sub_apply, intervalIntegral.integral_sub hfi hdi,
      hd0, sub_zero] using hm
  · intro z
    simp only [Pi.sub_apply, Phase.delta, hp z, hwp z,
      add_right_comm z (period : ℂ) (a : ℂ), hwp (z + (a : ℂ))]

end Normalize

end TwistBand
