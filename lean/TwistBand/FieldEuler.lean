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

private lemma field_reflect_deriv {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (conj x))
    (he : ∀ᶠ z in 𝓝 x, g (conj z) = conj (f z)) :
    deriv g (conj x) = conj (deriv f x) := by
  have hc : Continuous (fun z : ℂ => conj z) := continuous_star
  have hc' : Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ x at hz
    change conj z ≠ conj x
    intro e
    apply hz
    simpa using congrArg (fun w : ℂ => conj w) e
  have hx : g (conj x) = conj (f x) := he.self_of_nhds
  have hf' := (hc.tendsto (deriv f x)).comp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
  have hg' := (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp hc'
  refine tendsto_nhds_unique hg' (hf'.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, hz, hx]

private lemma field_reflect_slice {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L)
    (s t : ℂ → ComplexPlane) (x : ℂ)
    (hp : s x ∈ Ω)
    (hs : DifferentiableAt ℂ s x)
    (ht : DifferentiableAt ℂ t (conj x))
    (he : ∀ u : ℂ, t (conj u) = (conj (s u).1, conj (s u).2)) :
    deriv (fun u => L (t u)) (conj x) =
      conj (deriv (fun u => L (s u)) x) := by
  have hq : t (conj x) ∈ Ω := by
    rw [he]
    exact (gen.symmetric _ hp).1
  refine field_reflect_deriv
    (f := fun u => L (s u)) (g := fun u => L (t u)) (x := x)
    ((gen.holomorphic _ hp).differentiableAt.comp x hs)
    ((gen.holomorphic _ hq).differentiableAt.comp (conj x) ht) ?_
  have hm : ∀ᶠ u in 𝓝 x, s u ∈ Ω :=
    hs.continuousAt.tendsto.eventually
      (show ∀ᶠ q in 𝓝 (s x), q ∈ Ω from gen.op.mem_nhds hp)
  filter_upwards [hm] with u hu
  change L (t (conj u)) = conj (L (s u))
  rw [he]
  exact (gen.symmetric _ hu).2

private lemma field_partial_real {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (gen : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁ L (conj x) (conj X) = conj (L₁ L x X) ∧
    L₂ L (conj x) (conj X) = conj (L₂ L x X) := by
  constructor
  · exact field_reflect_slice gen
      (fun u => (u,X)) (fun u => (u,conj X)) x hp
      (by fun_prop) (by fun_prop) (fun _ => rfl)
  · exact field_reflect_slice gen
      (fun u => (x,u)) (fun u => (conj x,u)) X hp
      (by fun_prop) (by fun_prop) (fun _ => rfl)

private lemma field_pair {f g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (f w,g w)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma field_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  first
  | exact hg.comp hf
  | exact hg.comp z hf

private lemma field_points {Ω : Set ComplexPlane} {α r d a : ℝ}
    {V : Trial} {y t : ℂ}
    (hd : 0 < d) (ha : a+d ≤ r) (fit : fits Ω α r d V)
    (hz : (y,t) ∈ closedBox α a d) :
    (y,t) ∈ closedBox α r d ∧
    (y+t,t) ∈ closedBox α r d ∧
    (y-t,t) ∈ closedBox α r d ∧
    (V y t,V (y+t) t) ∈ Ω ∧
    (V (y-t) t,V y t) ∈ Ω := by
  change |y.im| ≤ a ∧ ‖t - (α : ℂ)‖ ≤ d at hz
  have ht : |t.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α : ℂ))).trans hz.2
  obtain ⟨hyl,hyu⟩ := abs_le.mp hz.1
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  have h0 : (y,t) ∈ closedBox α r d :=
    ⟨hz.1.trans (by linarith), hz.2⟩
  have hp : (y+t,t) ∈ closedBox α r d := by
    refine ⟨?_, hz.2⟩
    change |(y+t).im| ≤ r
    rw [Complex.add_im, abs_le]
    constructor <;> linarith
  have hm : (y-t,t) ∈ closedBox α r d := by
    refine ⟨?_, hz.2⟩
    change |(y-t).im| ≤ r
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith
  refine ⟨h0, hp, hm, fit (y,t) h0, ?_⟩
  simpa only [sub_add_cancel] using fit (y-t,t) hm

private lemma field_formula (L : ComplexPlane → ℂ) (V : Trial) (y t : ℂ) :
    euler L (sectionAt V t) t y =
      slope V y t *
        (L₁ L (V y t) (V (y+t) t) + L₂ L (V (y-t) t) (V y t)) := by
  rfl

theorem euler_field {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {α r d a : ℝ} {V : Trial}
    (gen : Generating F U Ω L) (h : Shape α r d V) (hsl : Raw α a d (slope V))
    (hd : 0 < d) (ha : a+d ≤ r) (fit : fits Ω α r d V) :
    Raw α a d (fun y t => euler L (sectionAt V t) t y) := by
  have hL : edgeReg Ω L :=
    ⟨gen.holomorphic, fun p hp => (gen.periodic p hp).2.2⟩
  have h₁ := edge_reg_first gen hL
  have h₂ := edge_reg_second gen hL
  constructor
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0,hp,hm,hf,hb⟩ := field_points hd ha fit hz
    have hy : AnalyticAt ℂ (fun w : ComplexPlane => w.1) (y,t) := by
      apply (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    have ht : AnalyticAt ℂ (fun w : ComplexPlane => w.2) (y,t) := by
      apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    have hv : AnalyticAt ℂ (Function.uncurry V) (y,t) :=
      h.analytic (y,t) h0
    have hvp : AnalyticAt ℂ
        (fun w : ComplexPlane => V (w.1+w.2) w.2) (y,t) :=
      field_comp (field_pair (hy.add ht) ht) (h.analytic (y+t,t) hp)
    have hvm : AnalyticAt ℂ
        (fun w : ComplexPlane => V (w.1-w.2) w.2) (y,t) :=
      field_comp (field_pair (hy.sub ht) ht) (h.analytic (y-t,t) hm)
    have hforward := field_comp (field_pair hv hvp) (h₁.1 _ hf)
    have hbackward := field_comp (field_pair hvm hv) (h₂.1 _ hb)
    exact (hsl.an (y,t) hz).mul (hforward.add hbackward)
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0,hp,hm,hf,hb⟩ := field_points hd ha fit hz
    have hs : slope V (y+period) t = slope V y t :=
      hsl.period_eq (y,t) hz
    have hv : ∀ u : ℂ, (u,t) ∈ closedBox α r d →
        V (u+period) t = V u t + period :=
      fun u hu => h.degree (u,t) hu
    have hf' : L₁ L (V y t + period) (V (y+t) t + period) =
        L₁ L (V y t) (V (y+t) t) :=
      h₁.2 _ hf
    have hb' : L₂ L (V (y-t) t + period) (V y t + period) =
        L₂ L (V (y-t) t) (V y t) :=
      h₂.2 _ hb
    change euler L (sectionAt V t) t (y+period) =
      euler L (sectionAt V t) t y
    rw [field_formula, field_formula, hs,
      show y + (period : ℂ) + t = y + t + period by ring,
      show y + (period : ℂ) - t = y - t + period by ring,
      hv y h0, hv (y+t) hp, hv (y-t) hm, hf', hb']
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0,hp,hm,hf,hb⟩ := field_points hd ha fit hz
    have hs : slope V (conj y) (conj t) = conj (slope V y t) :=
      hsl.real (y,t) hz
    have hv : ∀ u : ℂ, (u,t) ∈ closedBox α r d →
        V (conj u) (conj t) = conj (V u t) :=
      fun u hu => h.real (u,t) hu
    change euler L (sectionAt V (conj t)) (conj t) (conj y) =
      conj (euler L (sectionAt V t) t y)
    rw [field_formula, field_formula, hs,
      show conj y + conj t = conj (y+t) by rw [map_add],
      show conj y - conj t = conj (y-t) by rw [map_sub],
      hv y h0, hv (y+t) hp, hv (y-t) hm,
      (field_partial_real gen hf).1, (field_partial_real gen hb).2,
      map_mul, map_add]

end Joint

end TwistBand
