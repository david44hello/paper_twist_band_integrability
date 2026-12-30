-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma momentum_slice_deriv {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} (h : Generating F U Ω L)
    (x X : ℂ) (hz : (x, X) ∈ Ω) :
    HasDerivAt (fun a => L (a, X)) (fderiv ℂ L (x, X) (1, 0)) x := by
  have he : HasDerivAt (fun a : ℂ => (a, X)) ((1, 0) : ComplexPlane) x := by
    first
    | exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x X)
    | let i : ℂ →L[ℂ] ComplexPlane := ContinuousLinearMap.inl ℂ ℂ ℂ
      have hi : HasFDerivAt i i x := i.hasFDerivAt
      have heq : (fun a : ℂ => (a, X)) =
          (fun a : ℂ => i a + ((0, X) : ComplexPlane)) := by
        funext a
        change (a, X) = (a + 0, 0 + X)
        rw [add_zero, zero_add]
      rw [heq]
      exact hi.hasDerivAt.add_const ((0, X) : ComplexPlane)
  exact (h.holomorphic (x, X) hz).differentiableAt.hasFDerivAt.comp_hasDerivAt x he

private lemma momentum_translate {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} (h : Generating F U Ω L)
    (x X : ℂ) (hz : (x, X) ∈ Ω) :
    L₁ L (x + period) (X + period) = L₁ L x X := by
  have hm : ∀ᶠ a : ℂ in 𝓝 x, (a, X) ∈ Ω := by
    have hc : Continuous (fun a : ℂ => (a, X)) := by fun_prop
    exact (h.op.preimage hc).mem_nhds hz
  have heq : (fun a : ℂ => L (a + period, X + period)) =ᶠ[𝓝 x]
      (fun a => L (a, X)) := by
    filter_upwards [hm] with a ha
    exact (h.periodic (a, X) ha).2.2
  have hs := momentum_slice_deriv h (x + period) (X + period)
    (h.periodic (x, X) hz).1
  have hd : HasDerivAt (fun a : ℂ => L (a + period, X + period))
      (fderiv ℂ L (x + period, X + period) (1, 0)) x := by
    simpa only [Function.comp_def, mul_one] using
      hs.comp x ((hasDerivAt_id' x).add_const (period : ℂ))
  unfold L₁
  exact hs.deriv.trans (hd.deriv.symm.trans heq.deriv_eq)

private lemma momentum_direction_analytic {L : ComplexPlane → ℂ}
    {z : ComplexPlane} (hz : AnalyticAt ℂ L z) :
    AnalyticAt ℂ (fun w => fderiv ℂ L w (1, 0)) z := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ComplexPlane)
  have hev : AnalyticAt ℂ ev (fderiv ℂ L z) := by
    apply ContinuousLinearMap.analyticAt
  exact hev.comp hz.fderiv

theorem analytic_momentum {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : ℝ → ℝ} {α : ℝ} (h : Generating F U Ω L)
    (pairs : ∀ y, ((V y : ℂ),(V (y+α) : ℂ)) ∈ Ω)
    (ha : AnalyticOnNhd ℝ V univ) (hl : Lift V) :
    AnalyticOnNhd ℝ (fun y => (L₁ L (V y) (V (y+α))).re) univ ∧
    Function.Periodic (fun y => (L₁ L (V y) (V (y+α))).re) period := by
  constructor
  · let W : ℝ → ComplexPlane := fun y => ((V y : ℂ), (V (y + α) : ℂ))
    let D : ComplexPlane → ℂ := fun z => fderiv ℂ L z (1, 0)
    have heq : (fun y => (L₁ L (V y) (V (y+α))).re) =
        (fun y => (D (W y)).re) := by
      funext y
      exact congrArg Complex.re
        (momentum_slice_deriv h (V y) (V (y + α)) (pairs y)).deriv
    rw [heq]
    intro y _
    have hcast (t : ℝ) : AnalyticAt ℝ (fun u : ℝ => (u : ℂ)) t := by
      change AnalyticAt ℝ Complex.ofRealCLM t
      apply ContinuousLinearMap.analyticAt
    let T : ℝ → ℝ := fun t => t + α
    have ht : AnalyticAt ℝ T y :=
      analyticAt_id.add analyticAt_const
    have hv : AnalyticAt ℝ (fun t => (V t : ℂ)) y :=
      (hcast (V y)).comp (ha y (mem_univ y))
    have hvt : AnalyticAt ℝ V (T y) :=
      ha (T y) (mem_univ _)
    have hva : AnalyticAt ℝ (fun t => (V (t + α) : ℂ)) y :=
      ((hcast (V (T y))).comp hvt).comp ht
    have hw : AnalyticAt ℝ W y := by
      first
      | exact hv.prodMk hva
      | exact hv.prod hva
    have hd : AnalyticAt ℂ D (W y) :=
      momentum_direction_analytic (h.holomorphic (W y) (pairs y))
    have hdr : AnalyticAt ℝ D (W y) := by
      first
      | exact hd.restrictScalars ℝ
      | exact hd.restrictScalars
    have hre : AnalyticAt ℝ Complex.reCLM (D (W y)) := by
      apply ContinuousLinearMap.analyticAt
    exact (hre.comp hdr).comp hw
  · intro y
    change (L₁ L (V (y + period)) (V (y + period + α))).re =
      (L₁ L (V y) (V (y + α))).re
    rw [add_right_comm y period α, hl y, hl (y + α),
      Complex.ofReal_add, Complex.ofReal_add]
    exact congrArg Complex.re
      (momentum_translate h (V y) (V (y + α)) (pairs y))

end TwistBand
