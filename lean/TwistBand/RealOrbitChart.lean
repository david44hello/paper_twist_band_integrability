-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma orbit_slice_deriv {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} (h : Generating F U Ω L)
    (x X : ℂ) (hz : (x, X) ∈ Ω) :
    L₁ L x X = fderiv ℂ L (x, X) (1, 0) := by
  have hs : HasDerivAt (fun a : ℂ => (a, X)) (1, 0) x := by
    first
    | exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x X)
    | exact (hasDerivAt_id' x).prod (hasDerivAt_const x X)
  have hd : HasDerivAt (fun a => L (a, X)) (fderiv ℂ L (x, X) (1, 0)) x :=
    (h.holomorphic (x, X) hz).differentiableAt.hasFDerivAt.comp_hasDerivAt x hs
  exact hd.deriv

private lemma orbit_momentum_analytic {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} (h : Generating F U Ω L)
    (z : ComplexPlane) (hz : z ∈ Ω) :
    AnalyticAt ℝ (fun w : ComplexPlane => L₁ L w.1 w.2) z := by
  let A : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (1, 0)
  have ha : AnalyticAt ℂ (A ∘ fderiv ℂ L) z := by
    apply AnalyticAt.comp
    · apply ContinuousLinearMap.analyticAt
    · exact (h.holomorphic z hz).fderiv
  have hl : AnalyticAt ℂ (fun w : ComplexPlane => L₁ L w.1 w.2) z := by
    refine ha.congr ?_
    filter_upwards [h.op.mem_nhds hz] with w hw
    exact (orbit_slice_deriv h w.1 w.2 hw).symm
  first
  | exact hl.restrictScalars ℝ
  | exact hl.restrictScalars

private lemma orbit_pair_analytic {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G} {g : E → H} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun u => (f u, g u)) x := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma orbit_chart_analytic {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {T : Set ℝ}
    (h : Generating F U Ω L)
    (V : Plane → ℝ) (hv : AnalyticOnNhd ℝ V (cylinder T))
    (hp : ∀ t ∈ T, ∀ y, ((V (y,t) : ℂ), (V (y+t,t) : ℂ)) ∈ Ω) :
    AnalyticOnNhd ℝ
      (fun z : Plane => (V z, (L₁ L (V z) (V (z.1 + z.2, z.2))).re))
      (cylinder T) := by
  intro z hz
  let S : Plane →L[ℝ] Plane :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let W : Plane → ComplexPlane :=
    fun u => ((V u : ℂ), (V (u.1 + u.2, u.2) : ℂ))
  have hs : AnalyticAt ℝ (V ∘ S) z := by
    apply AnalyticAt.comp
    · exact hv (S z) hz
    · apply ContinuousLinearMap.analyticAt
  have h₁ : AnalyticAt ℝ (Complex.ofRealCLM ∘ V) z := by
    apply AnalyticAt.comp
    · apply ContinuousLinearMap.analyticAt
    · exact hv z hz
  have h₂ : AnalyticAt ℝ (Complex.ofRealCLM ∘ (V ∘ S)) z := by
    apply AnalyticAt.comp
    · apply ContinuousLinearMap.analyticAt
    · exact hs
  have hw : AnalyticAt ℝ W z := orbit_pair_analytic h₁ h₂
  have hm : AnalyticAt ℝ
      (Complex.reCLM ∘ ((fun w : ComplexPlane => L₁ L w.1 w.2) ∘ W)) z := by
    apply AnalyticAt.comp
    · apply ContinuousLinearMap.analyticAt
    · apply AnalyticAt.comp
      · exact orbit_momentum_analytic h (W z) (hp z.2 hz z.1)
      · exact hw
  exact orbit_pair_analytic (hv z hz) hm

theorem chart_from_orbits {U : Set Plane} {F : Plane → Plane} {γ : ℝ → ℝ → ℝ}
    {D T : Set ℝ} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} (h : Generating F U Ω L)
    (hT : Interval T) (V : Plane → ℝ) (hv : AnalyticOnNhd ℝ V (cylinder T))
    (hd : ∀ t ∈ T, Lift (fun y => V (y,t)))
    (hs : ∀ t ∈ T, ∀ y, 0 < deriv (fun v => V (v,t)) y)
    (hp : ∀ t ∈ T, ∀ y, ((V (y,t) : ℂ), (V (y+t,t) : ℂ)) ∈ Ω)
    (he : ∀ t ∈ T, ∀ y, L₁ L (V (y,t)) (V (y+t,t)) + L₂ L (V (y-t,t)) (V (y,t)) = 0)
    (hb : ∀ t ∈ T, ∀ y, inBand γ D (V (y,t)) (L₁ L (V (y,t)) (V (y+t,t))).re) :
    ∃ Φ, Family F D γ T Φ := by
  let Φ : Plane → Plane :=
    fun z => (V z, (L₁ L (V z) (V (z.1 + z.2, z.2))).re)
  refine ⟨Φ, hT, orbit_chart_analytic h V hv hp, ?_, ?_, hs, ?_⟩
  · intro z hz
    obtain ⟨c, hc, hγ⟩ := hb z.2 hz z.1
    exact ⟨(V z, c), hc, Prod.ext rfl hγ⟩
  · intro t ht y
    have hv' : AnalyticOnNhd ℝ (fun u : ℝ => V (u,t)) univ := by
      intro u _
      change AnalyticAt ℝ (V ∘ (fun a : ℝ => (a,t))) u
      apply AnalyticAt.comp
      · exact hv (u,t) ht
      · have hi : AnalyticAt ℝ (id : ℝ → ℝ) u := by
          apply analyticAt_id
        have hc : AnalyticAt ℝ (fun _ : ℝ => t) u := by
          apply analyticAt_const
        exact orbit_pair_analytic hi hc
    have hper := (analytic_momentum (V := fun u => V (u,t)) (α := t)
      h (hp t ht) hv' (hd t ht)).2
    exact Prod.ext (hd t ht y) (hper y)
  · intro t ht y
    have hF := (h.real (V (y,t)) (V (y+t,t)) (hp t ht y)).2.2
    have he' := he t ht (y+t)
    rw [add_sub_cancel_right] at he'
    have hRe := congrArg Complex.re he'
    simp only [Complex.add_re, Complex.zero_re] at hRe
    refine hF.trans (Prod.ext rfl ?_)
    change -(L₂ L (V (y,t)) (V (y+t,t))).re =
      (L₁ L (V (y+t,t)) (V (y+t+t,t))).re
    linarith

end TwistBand
