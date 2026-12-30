-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.ProjectSlice
public import TwistBand.StripInversionData
public import TwistBand.JetLift
public import TwistBand.FieldDifference

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}

private lemma mix_reflect_deriv {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (conj x))
    (he : ∀ᶠ z in 𝓝 x, g (conj z) = conj (f z)) :
    deriv g (conj x) = conj (deriv f x) := by
  have hc : Continuous (fun z : ℂ => conj z) := continuous_star
  have hmap : Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ x at hz
    change conj z ≠ conj x
    intro hzx
    apply hz
    simpa using congrArg (fun w : ℂ => conj w) hzx
  have h₁ := hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have h₂ := hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  have h₃ := (hc.tendsto (deriv f x)).comp h₁
  have hx : g (conj x) = conj (f x) := he.self_of_nhds
  have he' : ∀ᶠ z in 𝓝[≠] x, g (conj z) = conj (f z) :=
    he.filter_mono nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h₂.comp hmap) (h₃.congr' ?_)
  filter_upwards [he'] with z hz
  simp only [Function.comp_apply, slope_def_field, hz, hx, map_div₀, map_sub]

private lemma mix_slice_diff {G : ComplexPlane → ℂ}
    {i : ℂ → ComplexPlane} {z : ℂ}
    (hi : DifferentiableAt ℂ i z) (hg : AnalyticAt ℂ G (i z)) :
    DifferentiableAt ℂ (fun t => G (i t)) z := by
  exact hg.differentiableAt.comp z hi

private lemma mix_first_real
    (gen : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁ L (conj x) (conj X) = conj (L₁ L x X) := by
  exact (euler_partial_laws gen hp).2.1

private lemma mix_mixed_real
    (gen : Generating F U Ω L)
    (ha : AnalyticOnNhd ℂ (edgeD₁ L) Ω)
    {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁₂ L (conj x) (conj X) = conj (L₁₂ L x X) := by
  have hp' : (conj x,conj X) ∈ Ω := (gen.symmetric _ hp).1
  have hi : DifferentiableAt ℂ (fun z : ℂ => (x,z)) X := by
    fun_prop
  have hi' : DifferentiableAt ℂ (fun z : ℂ => (conj x,z)) (conj X) := by
    fun_prop
  have hf : DifferentiableAt ℂ (L₁ L x) X :=
    mix_slice_diff (G := edgeD₁ L) hi (ha _ hp)
  have hg : DifferentiableAt ℂ (L₁ L (conj x)) (conj X) :=
    mix_slice_diff (G := edgeD₁ L) hi' (ha _ hp')
  apply mix_reflect_deriv hf hg
  have hmem : ∀ᶠ z : ℂ in 𝓝 X, (x,z) ∈ Ω :=
    hi.continuousAt (gen.op.mem_nhds hp)
  filter_upwards [hmem] with z hz
  exact mix_first_real gen hz

private lemma mix_pair {f g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (f w,g w)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg
  | fun_prop

private lemma mix_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  exact hg.comp hf

private lemma mix_shift_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1+w.2,w.2)) z := by
  let P := ContinuousLinearMap.fst ℂ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℂ ℂ ℂ
  change AnalyticAt ℂ (⇑((P + Q).prod Q)) z
  apply ContinuousLinearMap.analyticAt

private lemma mix_points {y t : ℂ}
    (h : a+d ≤ r') (h' : r' ≤ r)
    (hz : (y,t) ∈ closedBox α a d) :
    (y,t) ∈ closedBox α r' d ∧
    (y+t,t) ∈ closedBox α r' d ∧
    (y,t) ∈ closedBox α r d ∧
    (y+t,t) ∈ closedBox α r d := by
  change |y.im| ≤ a ∧ ‖t - (α : ℂ)‖ ≤ d at hz
  have hd : 0 ≤ d := (norm_nonneg _).trans hz.2
  have ht : |t.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α : ℂ))).trans hz.2
  have hy : |y.im| ≤ r' := by
    linarith [hz.1]
  have hyt : |(y+t).im| ≤ r' := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans ((add_le_add hz.1 ht).trans h)
  exact ⟨⟨hy,hz.2⟩, ⟨hyt,hz.2⟩,
    ⟨hy.trans h',hz.2⟩, ⟨hyt.trans h',hz.2⟩⟩

private lemma mix_formula (L : ComplexPlane → ℂ) (V : Trial) (y t : ℂ) :
    coeff L (sectionAt V t) t y =
      Joint.slope V y t * Joint.slope V (y+t) t *
        L₁₂ L (V y t) (V (y+t) t) := by
  rfl

theorem coeff_raw (gen : Generating F U Ω L) (hv : Shape α r d V)
    (hs : Raw α r' d (Joint.slope V)) (h : a+d ≤ r') (h' : r' ≤ r)
    (hf : fits Ω α a d V) :
    Raw α a d (fun y t => coeff L (sectionAt V t) t y) := by
  have hreg : edgeReg Ω L :=
    ⟨gen.holomorphic, fun p hp => (gen.periodic p hp).2.2⟩
  have h₁ := edge_reg_first gen hreg
  have h₁₂ := edge_reg_second gen h₁
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y,t⟩ hz
    obtain ⟨hy, hyt, hy', hyt'⟩ := mix_points h h' hz
    have hshift := mix_shift_analytic (y,t)
    have hV₀ := hv.analytic (y,t) hy'
    have hV₁ := mix_comp hshift (hv.analytic (y+t,t) hyt')
    have hpair := mix_pair hV₀ hV₁
    have hp : (V y t,V (y+t) t) ∈ Ω := hf (y,t) hz
    have hmix := mix_comp hpair (h₁₂.1 _ hp)
    have hs₀ := hs.an (y,t) hy
    have hs₁ := mix_comp hshift (hs.an (y+t,t) hyt)
    exact (hs₀.mul hs₁).mul hmix
  · rintro ⟨y,t⟩ hz
    obtain ⟨hy, hyt, hy', hyt'⟩ := mix_points h h' hz
    have hp : (V y t,V (y+t) t) ∈ Ω := hf (y,t) hz
    have hper :
        L₁₂ L (V y t + period) (V (y+t) t + period) =
          L₁₂ L (V y t) (V (y+t) t) :=
      h₁₂.2 _ hp
    have hs₀ : Joint.slope V (y+period) t = Joint.slope V y t :=
      hs.period_eq (y,t) hy
    have hs₁ : Joint.slope V (y+t+period) t = Joint.slope V (y+t) t :=
      hs.period_eq (y+t,t) hyt
    have hv₀ : V (y+period) t = V y t + period :=
      hv.degree (y,t) hy'
    have hv₁ : V (y+t+period) t = V (y+t) t + period :=
      hv.degree (y+t,t) hyt'
    change coeff L (sectionAt V t) t (y+period) =
      coeff L (sectionAt V t) t y
    rw [mix_formula, mix_formula, add_right_comm y (period : ℂ) t,
      hs₀, hs₁, hv₀, hv₁, hper]
  · rintro ⟨y,t⟩ hz
    obtain ⟨hy, hyt, hy', hyt'⟩ := mix_points h h' hz
    have hp : (V y t,V (y+t) t) ∈ Ω := hf (y,t) hz
    have hreal := mix_mixed_real gen h₁.1 hp
    have hs₀ : Joint.slope V (conj y) (conj t) = conj (Joint.slope V y t) :=
      hs.real (y,t) hy
    have hs₁ : Joint.slope V (conj (y+t)) (conj t) =
        conj (Joint.slope V (y+t) t) :=
      hs.real (y+t,t) hyt
    have hv₀ : V (conj y) (conj t) = conj (V y t) :=
      hv.real (y,t) hy'
    have hv₁ : V (conj (y+t)) (conj t) = conj (V (y+t) t) :=
      hv.real (y+t,t) hyt'
    change coeff L (sectionAt V (conj t)) (conj t) (conj y) =
      conj (coeff L (sectionAt V t) t y)
    rw [mix_formula, mix_formula, ← map_add, hs₀, hs₁, hv₀, hv₁, hreal,
      map_mul, map_mul]

end Joint

end TwistBand
