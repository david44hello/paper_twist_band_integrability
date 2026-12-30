-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RealBranch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

private theorem deriv_real_trace {g : ℂ → ℂ} {u : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℂ g (t : ℂ)) (hu : DifferentiableAt ℝ u t)
    (he : ∀ᶠ y in 𝓝 t, g (Complex.ofReal y) = Complex.ofReal (u y)) :
    deriv g (t : ℂ) = Complex.ofReal (deriv u t) := by
  have hi : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hc : HasDerivAt (fun y : ℝ => g (y : ℂ)) (deriv g (t : ℂ)) t :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hi
  have hr : HasDerivAt (fun y : ℝ => Complex.ofReal (u y))
      (Complex.ofReal (deriv u t)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  exact hc.unique (hr.congr_of_eventuallyEq he)

private theorem differentiable_slices {𝕜 : Type} [RCLike 𝕜]
    {s : Set (𝕜 × 𝕜)} {g : 𝕜 × 𝕜 → 𝕜} {a b : 𝕜}
    (hs : IsOpen s) (hg : AnalyticOnNhd 𝕜 g s) (hp : (a,b) ∈ s) :
    DifferentiableAt 𝕜 (fun u => g (u,b)) a ∧
    DifferentiableAt 𝕜 (fun v => g (a,v)) b ∧
    DifferentiableAt 𝕜 (fun v => deriv (fun u => g (u,v)) a) b := by
  have hx : DifferentiableAt 𝕜 (fun u : 𝕜 => (u,b)) a := by
    fun_prop
  have hy : DifferentiableAt 𝕜 (fun v : 𝕜 => (a,v)) b := by
    fun_prop
  have hd := (hg (a,b) hp).differentiableAt
  refine ⟨hd.comp a hx, hd.comp b hy, ?_⟩
  have hD : DifferentiableAt 𝕜 (fun v : 𝕜 => fderiv 𝕜 g (a,v)) b :=
    (hg (a,b) hp).fderiv.differentiableAt.comp b hy
  have hconst : DifferentiableAt 𝕜 (fun _ : 𝕜 => ((1,0) : 𝕜 × 𝕜)) b := by
    fun_prop
  have heval : DifferentiableAt 𝕜
      (fun v : 𝕜 => fderiv 𝕜 g (a,v) (1,0)) b :=
    hD.clm_apply hconst
  refine (heval.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hy.continuousAt.eventually (hs.eventually_mem hp)] with v hv
  have hline : HasDerivAt (fun u : 𝕜 => (u,v)) ((1,0) : 𝕜 × 𝕜) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a v)
  exact ((hg (a,v) hv).differentiableAt.hasFDerivAt.comp_hasDerivAt a hline).deriv

theorem extension_partials {A : Set Plane} {f : Plane → ℝ} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} (h : Extension A f Ω L) (ho : IsOpen A)
    (ha : AnalyticOnNhd ℝ f A) (x : Plane) (hx : x ∈ A) :
    L₁ L x.1 x.2 = Complex.ofReal (dx f x) ∧ L₂ L x.1 x.2 = Complex.ofReal (dp f x) ∧
    L₁₂ L x.1 x.2 = Complex.ofReal (dp (dx f) x) := by
  have hR (p : Plane) (hp : p ∈ A) :=
    differentiable_slices (a := p.1) (b := p.2) ho ha hp
  have hC (p : Plane) (hp : p ∈ A) :=
    differentiable_slices (a := (p.1 : ℂ)) (b := (p.2 : ℂ))
      h.op h.analytic ((h.real p).2 hp)
  have h₁ : ∀ p ∈ A, L₁ L p.1 p.2 = Complex.ofReal (dx f p) := by
    intro p hp
    refine deriv_real_trace (hC p hp).1 (hR p hp).1 ?_
    have hc : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by
      fun_prop
    filter_upwards [hc.eventually (ho.eventually_mem hp)] with t ht
    exact h.agrees (t,p.2) ht
  have hc : ContinuousAt (fun t : ℝ => (x.1,t)) x.2 := by
    fun_prop
  have hmem : ∀ᶠ t in 𝓝 x.2, (x.1,t) ∈ A :=
    hc.eventually (ho.eventually_mem hx)
  refine ⟨h₁ x hx, ?_, ?_⟩
  · refine deriv_real_trace (hC x hx).2.1 (hR x hx).2.1 ?_
    filter_upwards [hmem] with t ht
    exact h.agrees (x.1,t) ht
  · refine deriv_real_trace (hC x hx).2.2 (hR x hx).2.2 ?_
    filter_upwards [hmem] with t ht
    exact h₁ (x.1,t) ht

end TwistBand
