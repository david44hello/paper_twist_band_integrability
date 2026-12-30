-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

theorem real_trace {α r d : ℝ} {V : Trial} (hr : 0 < r) (hd : 0 < d)
    (hv : Shape α r d V) :
    let W := fun p : Plane => (V p.1 p.2).re
    let T := Set.Ioo (α-d) (α+d)
    AnalyticOnNhd ℝ W (cylinder T) ∧ ∀ t ∈ T, Lift (fun y => W (y,t)) ∧
       ∀ y : ℝ, (W (y,t) : ℂ) = V y t ∧ deriv (fun x => W (x,t)) y = (slope V y t).re := by
  have hbox (y t : ℝ) (ht : t ∈ Set.Ioo (α-d) (α+d)) :
      ((y : ℂ), (t : ℂ)) ∈ closedBox α r d := by
    constructor
    · change |(y : ℂ).im| ≤ r
      simpa using hr.le
    · change ‖(t : ℂ) - (α : ℂ)‖ ≤ d
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      apply abs_le.mpr
      constructor
      · linarith [ht.1]
      · linarith [ht.2]
  dsimp only
  constructor
  · intro p hp
    let e : Plane →L[ℝ] ComplexPlane :=
      Complex.ofRealCLM.prodMap Complex.ofRealCLM
    have he : AnalyticAt ℝ e p := by
      apply ContinuousLinearMap.analyticAt
    have ha : AnalyticAt ℂ (Function.uncurry V) (e p) :=
      hv.analytic _ (hbox p.1 p.2 hp)
    have haR : AnalyticAt ℝ (Function.uncurry V) (e p) :=
      ha.restrictScalars
    have hve : AnalyticAt ℝ (Function.uncurry V ∘ e) p :=
      haR.comp he
    have hre : AnalyticAt ℝ Complex.reCLM ((Function.uncurry V ∘ e) p) := by
      apply ContinuousLinearMap.analyticAt
    have hfinal := hre.comp hve
    exact hfinal
  · intro t ht
    constructor
    · intro y
      have hdeg : V ((y : ℂ) + (period : ℂ)) t = V y t + period :=
        hv.degree _ (hbox y t ht)
      change (V ((y + period : ℝ) : ℂ) t).re = (V y t).re + period
      rw [Complex.ofReal_add, hdeg, Complex.add_re, Complex.ofReal_re]
    · intro y
      constructor
      · have hc : V y t = conj (V y t) := by
          simpa only [Complex.conj_ofReal] using hv.real _ (hbox y t ht)
        have hi := congrArg Complex.im hc
        rw [Complex.conj_im] at hi
        apply Complex.ext
        · rfl
        · change (0 : ℝ) = (V y t).im
          linarith
      · let i : ℂ → ComplexPlane := fun z => (z, (t : ℂ))
        have hinc : DifferentiableAt ℂ i (y : ℂ) := by
          unfold i
          fun_prop
        have houter : DifferentiableAt ℂ (Function.uncurry V) (i (y : ℂ)) :=
          (hv.analytic _ (hbox y t ht)).differentiableAt
        have hsec : DifferentiableAt ℂ (Function.uncurry V ∘ i) (y : ℂ) :=
          houter.comp (y : ℂ) hinc
        have hs : DifferentiableAt ℂ (sectionAt V t) (y : ℂ) :=
          hsec
        have hof : HasFDerivAt (fun x : ℝ => (x : ℂ)) Complex.ofRealCLM y :=
          Complex.ofRealCLM.hasFDerivAt
        have hcomp := (hs.hasFDerivAt.restrictScalars ℝ).comp y hof
        have hreal := Complex.reCLM.hasFDerivAt.comp y hcomp
        have hder := hreal.hasDerivAt.deriv
        change deriv (fun x : ℝ => (V x t).re) y =
          (fderiv ℂ (sectionAt V t) (y : ℂ) ((1 : ℝ) : ℂ)).re at hder
        rw [Complex.ofReal_one] at hder
        exact hder

end Joint

end TwistBand
