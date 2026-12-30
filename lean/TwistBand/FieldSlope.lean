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

private lemma slope_slice_diff {V : Trial} {y t : ℂ}
    (hv : AnalyticAt ℂ (Function.uncurry V) (y,t)) :
    DifferentiableAt ℂ (sectionAt V t) y := by
  have hi : DifferentiableAt ℂ (fun w : ℂ => (w,t)) y := by
    fun_prop
  exact hv.differentiableAt.comp y hi

private lemma slope_eq_fderiv {V : Trial} {z : ComplexPlane}
    (hv : AnalyticAt ℂ (Function.uncurry V) z) :
    Function.uncurry (slope V) z =
      fderiv ℂ (Function.uncurry V) z (1,0) := by
  exact (Phase.partials_at (L := Function.uncurry V)
    (x := z.1) (z := z.2) hv.differentiableAt).1

private lemma slope_analyticAt {V : Trial} {z : ComplexPlane}
    (hv : AnalyticAt ℂ (Function.uncurry V) z) :
    AnalyticAt ℂ (Function.uncurry (slope V)) z := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((1,0) : ComplexPlane)
  have hev : AnalyticAt ℂ ev (fderiv ℂ (Function.uncurry V) z) := by
    apply ContinuousLinearMap.analyticAt
  have hnear : ∀ᶠ q in 𝓝 z, AnalyticAt ℂ (Function.uncurry V) q := by
    first
    | exact hv.eventually_analyticAt
    | exact hv.eventually
    | exact isOpen_analyticAt.mem_nhds hv
  have heq : Function.uncurry (slope V) =ᶠ[𝓝 z]
      ev ∘ fderiv ℂ (Function.uncurry V) := by
    filter_upwards [hnear] with q hq
    exact slope_eq_fderiv hq
  apply (hev.comp hv.fderiv).congr
  first
  | exact heq.symm
  | exact heq

private lemma slope_near {y : ℂ} {r : ℝ} (hy : |y.im| < r) :
    ∀ᶠ w : ℂ in 𝓝 y, |w.im| < r := by
  have ho : IsOpen {w : ℂ | |w.im| < r} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  exact ho.mem_nhds hy

private lemma slope_conj_deriv {f : ℂ → ℂ} {y : ℂ}
    (hf : DifferentiableAt ℂ f y) :
    HasDerivAt (fun w : ℂ => conj (f (conj w)))
      (conj (deriv f y)) (conj y) := by
  apply HasDerivAt.conj_conj
  simpa using hf.hasDerivAt

theorem slope_field {α r d a : ℝ} {V : Trial} (ha : a < r) (h : Shape α r d V) :
    Raw α a d (slope V) := by
  constructor
  · intro z hz
    exact slope_analyticAt (h.analytic z ⟨hz.1.trans ha.le, hz.2⟩)
  · rintro ⟨y,t⟩ hz
    change |y.im| ≤ a ∧ ‖t - (α : ℂ)‖ ≤ d at hz
    have hy : |y.im| < r := lt_of_le_of_lt hz.1 ha
    have h₀ := slope_slice_diff (h.analytic (y,t) ⟨hy.le, hz.2⟩)
    have h₁ := slope_slice_diff (h.analytic (y + period,t)
      ⟨by simpa using hy.le, hz.2⟩)
    have hs := Phase.hasDerivAt_shift (period : ℂ) (sectionAt V t) y h₁
    have he : Phase.shift (period : ℂ) (sectionAt V t) =ᶠ[𝓝 y]
        (fun w => sectionAt V t w + period) := by
      filter_upwards [slope_near hy] with w hw
      exact h.degree (w,t) ⟨hw.le, hz.2⟩
    exact hs.deriv.symm.trans
      (he.deriv_eq.trans (h₀.hasDerivAt.add_const (period : ℂ)).deriv)
  · rintro ⟨y,t⟩ hz
    change |y.im| ≤ a ∧ ‖t - (α : ℂ)‖ ≤ d at hz
    have hy : |y.im| < r := lt_of_le_of_lt hz.1 ha
    have hcy : |(conj y).im| < r := by
      simpa using hy
    have hf := slope_slice_diff (h.analytic (y,t) ⟨hy.le, hz.2⟩)
    have hd := slope_conj_deriv hf
    have he : sectionAt V (conj t) =ᶠ[𝓝 (conj y)]
        (fun w : ℂ => conj (sectionAt V t (conj w))) := by
      filter_upwards [slope_near hcy] with w hw
      have hcw : |(conj w).im| ≤ r := by
        simpa using hw.le
      have hr : V (conj (conj w)) (conj t) = conj (V (conj w) t) :=
        h.real (conj w,t) ⟨hcw, hz.2⟩
      simpa [sectionAt] using hr
    exact he.deriv_eq.trans hd.deriv

end Joint

end TwistBand
