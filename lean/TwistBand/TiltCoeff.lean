-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma half_points {y t : ℂ} (hz : (y,t) ∈ box α r d (1/2)) :
    (y-t/2,t) ∈ closedBox α r d ∧
    (y+t/2,t) ∈ closedBox α r d := by
  have hy : |y.im| + 1/2 * |t.im| ≤ r := hz.1
  have ht : ‖t-(α:ℂ)‖ ≤ d := hz.2
  have hi := congrArg Complex.im (add_halves t)
  rw [Complex.add_im] at hi
  have hh : (t/2).im = t.im/2 := by linarith
  have hb : |y.im| + |(t/2).im| ≤ r := by
    rw [hh, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  constructor
  · refine ⟨?_, ht⟩
    change |(y-t/2).im| ≤ r
    rw [Complex.sub_im, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by simpa only [abs_neg] using hb)
  · refine ⟨?_, ht⟩
    change |(y+t/2).im| ≤ r
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans hb

private lemma half_pair {f g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (f w,g w)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma half_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  exact hg.comp hf

private lemma half_shifts_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1-w.2/2,w.2)) z ∧
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1+w.2/2,w.2)) z := by
  have hy : AnalyticAt ℂ (fun w : ComplexPlane => w.1) z := by
    apply (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
  have ht : AnalyticAt ℂ (fun w : ComplexPlane => w.2) z := by
    apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
  have hc : AnalyticAt ℂ (fun _ : ComplexPlane => (2:ℂ)⁻¹) z := by
    apply analyticAt_const
  have hh : AnalyticAt ℂ (fun w : ComplexPlane => w.2/2) z := by
    simp only [div_eq_mul_inv]
    exact ht.mul hc
  exact ⟨half_pair (hy.sub hh) ht, half_pair (hy.add hh) ht⟩

private lemma half_lift_analytic
    (hA : AnalyticOnNhd ℂ (Function.uncurry A) (closedBox α r d))
    {z : ComplexPlane} (hz : z ∈ box α r d (1/2)) :
    AnalyticAt ℂ (Function.uncurry (back A)) z ∧
    AnalyticAt ℂ (Function.uncurry (forward A)) z := by
  obtain ⟨hm,hp⟩ := half_points (y := z.1) (t := z.2) hz
  obtain ⟨hm',hp'⟩ := half_shifts_analytic z
  have hm'' := half_comp
    (f := fun w : ComplexPlane => (w.1-w.2/2,w.2))
    (g := Function.uncurry A) hm' (hA _ hm)
  have hp'' := half_comp
    (f := fun w : ComplexPlane => (w.1+w.2/2,w.2))
    (g := Function.uncurry A) hp' (hA _ hp)
  exact ⟨hm'',hp''⟩

private lemma skew_formula (L : ComplexPlane → ℂ) (V : Trial) (y t : ℂ) :
    skew L V y t =
      Joint.slope V (y-t/2) t * Joint.slope V (y+t/2) t *
        L₁₂ L (V (y-t/2) t) (V (y+t/2) t) := by
  unfold skew
  rw [← (show y-t/2+t = y+t/2 by ring)] <;>
    first
    | rfl
    | simp only [coeff, Joint.slope, sectionAt] <;> ring

private lemma tilt_reflect_deriv {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g (conj x))
    (he : ∀ᶠ z in 𝓝 x, g (conj z) = conj (f z)) :
    deriv g (conj x) = conj (deriv f x) := by
  have hc : Continuous (fun z : ℂ => conj z) := continuous_star
  have hm : Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ x at hz
    change conj z ≠ conj x
    intro h
    exact hz (by simpa using congrArg (fun w : ℂ => conj w) h)
  have hg' := (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp hm
  have hf' := (hc.tendsto (deriv f x)).comp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
  refine tendsto_nhds_unique hg' (hf'.congr' ?_)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz
  simp only [Function.comp_apply, slope_def_field, hz, he.self_of_nhds,
    map_div₀, map_sub]

private lemma tilt_slice_diff {G : ComplexPlane → ℂ}
    {j : ℂ → ComplexPlane} {z : ℂ}
    (hj : DifferentiableAt ℂ j z) (hg : AnalyticAt ℂ G (j z)) :
    DifferentiableAt ℂ (fun w => G (j w)) z := by
  exact hg.differentiableAt.comp z hj

private lemma tilt_direction_analytic {G H : ComplexPlane → ℂ}
    (ho : IsOpen Ω) (ha : AnalyticOnNhd ℂ G Ω)
    (u : ComplexPlane)
    (he : ∀ p ∈ Ω, H p = fderiv ℂ G p u) :
    AnalyticOnNhd ℂ H Ω := by
  intro z hz
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ u
  have hev : AnalyticAt ℂ ev (fderiv ℂ G z) := by
    apply ContinuousLinearMap.analyticAt
  have heq : H =ᶠ[𝓝 z] ev ∘ fderiv ℂ G := by
    filter_upwards [ho.mem_nhds hz] with p hp
    exact he p hp
  apply (hev.comp (ha z hz).fderiv).congr
  first
  | exact heq.symm
  | exact heq

private lemma tilt_edge_analytic (gen : Generating F U Ω L) :
    AnalyticOnNhd ℂ (edgeD₁ L) Ω ∧
    AnalyticOnNhd ℂ (fun z : ComplexPlane => L₁₂ L z.1 z.2) Ω := by
  have han : AnalyticOnNhd ℂ L Ω := by
    cases gen
    assumption
  have ha : AnalyticOnNhd ℂ (edgeD₁ L) Ω := by
    apply tilt_direction_analytic gen.op han (1,0)
    intro p hp
    exact (Phase.partials_at (L := L) (x := p.1) (z := p.2)
      (han p hp).differentiableAt).1
  refine ⟨ha, ?_⟩
  apply tilt_direction_analytic gen.op ha (0,1)
  intro p hp
  have h := Phase.partials_at (L := edgeD₁ L) (x := p.1) (z := p.2)
    (ha p hp).differentiableAt
  first
  | exact h.2
  | exact h.2.1

private lemma tilt_translate_deriv {f g : ℂ → ℂ} {x c : ℂ}
    (hf : DifferentiableAt ℂ f x)
    (he : ∀ᶠ z in 𝓝 x, g (z+c) = f z) :
    deriv g (x+c) = deriv f x := by
  have hi : HasDerivAt (fun z : ℂ => z-c) 1 (x+c) := by
    simpa using (hasDerivAt_id (x+c)).sub_const c
  have ht : Tendsto (fun z : ℂ => z-c) (𝓝 (x+c)) (𝓝 x) := by
    have ht' := hi.continuousAt
    change Tendsto (fun z : ℂ => z-c) (𝓝 (x+c)) (𝓝 (x+c-c)) at ht'
    rw [add_sub_cancel_right] at ht'
    exact ht'
  have heq : g =ᶠ[𝓝 (x+c)] f ∘ (fun z : ℂ => z-c) := by
    filter_upwards [ht.eventually he] with z hz
    change g (z-c+c) = f (z-c) at hz
    rw [sub_add_cancel] at hz
    exact hz
  have hf' : HasDerivAt f (deriv f x) ((fun z : ℂ => z-c) (x+c)) := by
    simpa only [add_sub_cancel_right] using hf.hasDerivAt
  have hd := (hf'.comp (x+c) hi).deriv
  exact heq.deriv_eq.trans (by simpa only [mul_one, one_mul] using hd)

private lemma tilt_mixed_period
    (gen : Generating F U Ω L)
    (ha : AnalyticOnNhd ℂ (edgeD₁ L) Ω)
    {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁₂ L (x+period) (X+period) = L₁₂ L x X := by
  have hlaw := euler_partial_laws gen hp
  first
  | grind
  | have hi : DifferentiableAt ℂ (fun z : ℂ => (x,z)) X := by
      fun_prop
    have hf : DifferentiableAt ℂ (L₁ L x) X :=
      tilt_slice_diff (G := edgeD₁ L) hi (ha _ hp)
    apply tilt_translate_deriv
      (f := L₁ L x) (g := L₁ L (x+period)) (c := (period:ℂ)) hf
    have hmem : ∀ᶠ z : ℂ in 𝓝 X, (x,z) ∈ Ω :=
      hi.continuousAt (gen.op.mem_nhds hp)
    filter_upwards [hmem] with z hz
    have hlaw' := euler_partial_laws gen hz
    first
    | grind
    | have han : AnalyticOnNhd ℂ L Ω := by
        cases gen
        assumption
      have hj : DifferentiableAt ℂ (fun w : ℂ => (w,z)) x := by
        fun_prop
      have hd : DifferentiableAt ℂ (fun w => L (w,z)) x :=
        tilt_slice_diff (G := L) hj (han _ hz)
      apply tilt_translate_deriv
        (f := fun w => L (w,z))
        (g := fun w => L (w,z+period))
        (c := (period:ℂ)) hd
      have hnear : ∀ᶠ w : ℂ in 𝓝 x, (w,z) ∈ Ω :=
        hj.continuousAt (gen.op.mem_nhds hz)
      filter_upwards [hnear] with w hw
      cases gen
      first
      | solve_by_elim (maxDepth := 4) only [*, And.right, And.left]
      | grind

private lemma tilt_first_real
    (gen : Generating F U Ω L) {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁ L (conj x) (conj X) = conj (L₁ L x X) := by
  exact (euler_partial_laws gen hp).2.1

private lemma tilt_mixed_real
    (gen : Generating F U Ω L)
    (ha : AnalyticOnNhd ℂ (edgeD₁ L) Ω)
    {x X : ℂ} (hp : (x,X) ∈ Ω) :
    L₁₂ L (conj x) (conj X) = conj (L₁₂ L x X) := by
  have hp' : (conj x,conj X) ∈ Ω := (gen.symmetric _ hp).1
  have hi : DifferentiableAt ℂ (fun z : ℂ => (x,z)) X := by
    fun_prop
  have hj : DifferentiableAt ℂ (fun z : ℂ => (conj x,z)) (conj X) := by
    fun_prop
  have hf : DifferentiableAt ℂ (L₁ L x) X :=
    tilt_slice_diff (G := edgeD₁ L) hi (ha _ hp)
  have hg : DifferentiableAt ℂ (L₁ L (conj x)) (conj X) :=
    tilt_slice_diff (G := edgeD₁ L) hj (ha _ hp')
  apply tilt_reflect_deriv hf hg
  have he : ∀ᶠ z in 𝓝 X, (x,z) ∈ Ω :=
    hi.continuousAt (gen.op.mem_nhds hp)
  filter_upwards [he] with z hz
  exact tilt_first_real gen hz

private lemma tilt_patch_edge_zero
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {y t : ℂ} (hy : (y,t) ∈ closedBox α r d)
    (hy' : (y+t,t) ∈ closedBox α r d) :
    (V y t,V (y+t) t) ∈ Ω ∧
    GoodValue M⁻¹ M (coeff L (sectionAt V t) t y) := by
  have hx : y+t ∈ strip r := hy'.1
  have hdist : ‖y+t-(y+t)‖ ≤ 2*a := by
    rw [sub_self, norm_zero]
    exact mul_nonneg (by norm_num) ha
  have he := p.edge (y,t) hy (y+t) hx hdist
  exact ⟨he.1, he.2.2.2⟩

private lemma tilt_patch_half_edge
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 ≤ d)
    {y t : ℂ} (hz : (y,t) ∈ box α r d (1/2)) :
    (V (y-t/2) t,V (y+t/2) t) ∈ Ω ∧
    GoodValue M⁻¹ M (skew L V y t) := by
  obtain ⟨hm,hp⟩ := half_points hz
  have he : y-t/2+t = y+t/2 := by ring
  have hp' : (y-t/2+t,t) ∈ closedBox α r d := by
    rw [he]
    exact hp
  obtain ⟨hΩ,hgood⟩ := tilt_patch_edge_zero p ha hd hm hp'
  rw [he] at hΩ
  exact ⟨hΩ,hgood⟩

private lemma skew_analytic
    (hv : AnalyticOnNhd ℂ (Function.uncurry V) (closedBox α r d))
    (hs : Raw α r d (Joint.slope V))
    (ha : AnalyticOnNhd ℂ (fun z : ComplexPlane => L₁₂ L z.1 z.2) Ω)
    (hf : ∀ z ∈ box α r d (1/2),
      (V (z.1-z.2/2) z.2,V (z.1+z.2/2) z.2) ∈ Ω) :
    AnalyticOnNhd ℂ (Function.uncurry (skew L V)) (box α r d (1/2)) := by
  have he : Function.uncurry (skew L V) =
      fun z : ComplexPlane =>
        back (Joint.slope V) z.1 z.2 * forward (Joint.slope V) z.1 z.2 *
          L₁₂ L (back V z.1 z.2) (forward V z.1 z.2) := by
    funext z
    exact skew_formula L V z.1 z.2
  rw [he]
  intro z hz
  obtain ⟨hvm,hvp⟩ := half_lift_analytic hv hz
  obtain ⟨hsm,hsp⟩ := half_lift_analytic hs.an hz
  have hpair := half_pair hvm hvp
  have hmix := half_comp hpair (ha _ (hf z hz))
  exact (hsm.mul hsp).mul hmix

private lemma skew_period
    (hv : ∀ z ∈ closedBox α r d, V (z.1+period) z.2 = V z.1 z.2 + period)
    (hs : Raw α r d (Joint.slope V))
    (hp : ∀ x X : ℂ, (x,X) ∈ Ω →
      L₁₂ L (x+period) (X+period) = L₁₂ L x X)
    {y t : ℂ} (hz : (y,t) ∈ box α r d (1/2))
    (hf : (V (y-t/2) t,V (y+t/2) t) ∈ Ω) :
    skew L V (y+period) t = skew L V y t := by
  obtain ⟨hm,hp'⟩ := half_points hz
  have em : y+(period:ℂ)-t/2 = y-t/2+period := by ring
  have ep : y+(period:ℂ)+t/2 = y+t/2+period := by ring
  rw [skew_formula, skew_formula, em, ep, hs.period_eq _ hm,
    hs.period_eq _ hp', hv _ hm, hv _ hp', hp _ _ hf]

private lemma skew_real
    (hv : ∀ z ∈ closedBox α r d,
      V (conj z.1) (conj z.2) = conj (V z.1 z.2))
    (hs : Raw α r d (Joint.slope V))
    (hc : ∀ x X : ℂ, (x,X) ∈ Ω →
      L₁₂ L (conj x) (conj X) = conj (L₁₂ L x X))
    {y t : ℂ} (hz : (y,t) ∈ box α r d (1/2))
    (hf : (V (y-t/2) t,V (y+t/2) t) ∈ Ω) :
    skew L V (conj y) (conj t) = conj (skew L V y t) := by
  obtain ⟨hm,hp⟩ := half_points hz
  have htwo : conj (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  have em : conj y-conj t/2 = conj (y-t/2) := by
    rw [map_sub, map_div₀, htwo]
  have ep : conj y+conj t/2 = conj (y+t/2) := by
    rw [map_add, map_div₀, htwo]
  rw [skew_formula, skew_formula, em, ep, hs.real _ hm,
    hs.real _ hp, hv _ hm, hv _ hp, hc _ _ hf, map_mul, map_mul]

theorem skew_regular (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r' < r) :
    Regular α r' d (1/2) (skew L V) ∧
    ∀ z ∈ box α r' d (1/2), GoodValue M⁻¹ M (skew L V z.1 z.2) := by
  obtain ⟨hfirst,hmix⟩ := tilt_edge_analytic gen
  have hs : Raw α r' d (Joint.slope V) := slope_field hr p.lift
  have p' := p.shrink hr.le (le_refl d)
  have hedge : ∀ z ∈ box α r' d (1/2),
      (V (z.1-z.2/2) z.2,V (z.1+z.2/2) z.2) ∈ Ω ∧
      GoodValue M⁻¹ M (skew L V z.1 z.2) := by
    rintro ⟨y,t⟩ hz
    exact tilt_patch_half_edge p' ha hd hz
  have hper : ∀ x X : ℂ, (x,X) ∈ Ω →
      L₁₂ L (x+period) (X+period) = L₁₂ L x X := by
    intro x X hx
    exact tilt_mixed_period gen hfirst hx
  have hreal : ∀ x X : ℂ, (x,X) ∈ Ω →
      L₁₂ L (conj x) (conj X) = conj (L₁₂ L x X) := by
    intro x X hx
    exact tilt_mixed_real gen hfirst hx
  refine ⟨⟨?_, ?_, ?_⟩, fun z hz => (hedge z hz).2⟩
  · exact skew_analytic p'.lift.analytic hs hmix (fun z hz => (hedge z hz).1)
  · rintro ⟨y,t⟩ hz
    exact skew_period p'.lift.degree hs hper hz (hedge _ hz).1
  · rintro ⟨y,t⟩ hz
    exact skew_real p'.lift.real hs hreal hz (hedge _ hz).1

end Tilt

end TwistBand
