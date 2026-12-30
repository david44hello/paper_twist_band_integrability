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

private lemma te_points {z : ComplexPlane} (hz : z ∈ box α r' d 1) :
    z ∈ closedBox α r' d ∧
    (z.1+z.2,z.2) ∈ closedBox α r' d ∧
    (z.1-z.2,z.2) ∈ closedBox α r' d := by
  have h : |z.1.im| + 1 * |z.2.im| ≤ r' := hz.1
  rw [one_mul] at h
  have ht : ‖z.2-(α:ℂ)‖ ≤ d := hz.2
  have h0 : |z.1.im| ≤ r' :=
    (le_add_of_nonneg_right (abs_nonneg z.2.im)).trans h
  have hp : |(z.1+z.2).im| ≤ r' := by
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans h
  have hm : |(z.1-z.2).im| ≤ r' := by
    rw [Complex.sub_im]
    exact (abs_sub _ _).trans h
  exact ⟨⟨h0, ht⟩, ⟨hp, ht⟩, ⟨hm, ht⟩⟩

private lemma te_pair {f g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (f w, g w)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma te_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  first
  | exact hg.comp hf
  | exact hg.comp z hf

private lemma te_shifts (z : ComplexPlane) :
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1+w.2,w.2)) z ∧
    AnalyticAt ℂ (fun w : ComplexPlane => (w.1-w.2,w.2)) z := by
  have h₁ : AnalyticAt ℂ (fun w : ComplexPlane => w.1) z := by
    apply (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
  have h₂ : AnalyticAt ℂ (fun w : ComplexPlane => w.2) z := by
    apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
  exact ⟨te_pair (h₁.add h₂) h₂, te_pair (h₁.sub h₂) h₂⟩

private def te_edge_laws (Ω : Set ComplexPlane) (D : ℂ → ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (Function.uncurry D) Ω ∧
  (∀ x X : ℂ, (x,X) ∈ Ω →
    D (x+period) (X+period) = D x X) ∧
  (∀ x X : ℂ, (x,X) ∈ Ω →
    D (conj x) (conj X) = conj (D x X))

private lemma te_translate (gen : Generating F U Ω L) :
    ∀ z ∈ Ω, L (z.1+period,z.2+period) = L z := by
  intro z hz
  exact (gen.periodic z hz).2.2

private lemma te_partial_analytic (gen : Generating F U Ω L)
    (D : ℂ → ℂ → ℂ) (u : ComplexPlane)
    (hD : ∀ z ∈ Ω, D z.1 z.2 = fderiv ℂ L z u) :
    AnalyticOnNhd ℂ (Function.uncurry D) Ω := by
  intro z hz
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ u
  have hev : AnalyticAt ℂ ev (fderiv ℂ L z) := by
    apply ContinuousLinearMap.analyticAt
  have heq : Function.uncurry D =ᶠ[𝓝 z] ev ∘ fderiv ℂ L := by
    filter_upwards [gen.op.mem_nhds hz] with q hq
    exact hD q hq
  apply (hev.comp (gen.holomorphic z hz).fderiv).congr
  first
  | exact heq.symm
  | exact heq

private lemma te_slice_laws (gen : Generating F U Ω L)
    (s p c : ℂ → ComplexPlane) (x : ℂ)
    (hp : s x ∈ Ω)
    (hs : DifferentiableAt ℂ s x)
    (hper : ∀ u : ℂ, p (u+period) =
      ((s u).1+period,(s u).2+period))
    (hconj : ∀ u : ℂ, c (conj u) =
      (conj (s u).1,conj (s u).2)) :
    deriv (fun u => L (p u)) (x+period) =
      deriv (fun u => L (s u)) x ∧
    deriv (fun u => L (c u)) (conj x) =
      conj (deriv (fun u => L (s u)) x) := by
  let f : ℂ → ℂ := fun u => L (s u)
  have hf : DifferentiableAt ℂ f x :=
    (gen.holomorphic _ hp).differentiableAt.comp x hs
  have hm : ∀ᶠ u in 𝓝 x, s u ∈ Ω :=
    hs.continuousAt.tendsto.eventually
      (show ∀ᶠ q in 𝓝 (s x), q ∈ Ω from gen.op.mem_nhds hp)
  constructor
  · have hu : HasDerivAt (fun u : ℂ => u - period) 1 (x+period) := by
      simpa using (hasDerivAt_id' (x+(period:ℂ))).sub_const (period:ℂ)
    have hf' : HasDerivAt f (deriv f x) (x+period-period) := by
      rw [add_sub_cancel_right]
      exact hf.hasDerivAt
    have hd : HasDerivAt (fun u : ℂ => f (u-period))
        (deriv f x) (x+period) := by
      simpa only [Function.comp_def, mul_one, one_mul, smul_eq_mul] using
        hf'.comp (x+(period:ℂ)) hu
    have ht : Tendsto (fun u : ℂ => u-period)
        (𝓝 (x+period)) (𝓝 x) := by
      simpa using hu.continuousAt.tendsto
    have he : (fun u => L (p u)) =ᶠ[𝓝 (x+period)]
        (fun u : ℂ => f (u-period)) := by
      filter_upwards [ht.eventually hm] with u hu'
      have eq := hper (u-period)
      rw [sub_add_cancel] at eq
      change L (p u) = L (s (u-period))
      rw [eq]
      exact te_translate gen (s (u-period)) hu'
    exact he.deriv_eq.trans hd.deriv
  · have hd : HasDerivAt (fun w : ℂ => conj (f (conj w)))
        (conj (deriv f x)) (conj x) := by
      simpa only [Function.comp_def] using
        (HasDerivAt.conj_conj (𝕜 := ℂ) (f := f) (x := x)
          (f' := deriv f x) hf.hasDerivAt)
    have hc : Continuous (fun w : ℂ => conj w) := continuous_star
    have ht : Tendsto (fun w : ℂ => conj w)
        (𝓝 (conj x)) (𝓝 x) := by
      simpa using hc.tendsto (conj x)
    have he : (fun u => L (c u)) =ᶠ[𝓝 (conj x)]
        (fun u : ℂ => conj (f (conj u))) := by
      filter_upwards [ht.eventually hm] with u hu
      have eq : c u =
          (conj (s (conj u)).1,conj (s (conj u)).2) := by
        simpa using hconj (conj u)
      change L (c u) = conj (L (s (conj u)))
      rw [eq]
      exact (gen.symmetric _ hu).2
    exact he.deriv_eq.trans hd.deriv

private lemma te_partials (gen : Generating F U Ω L) :
    te_edge_laws Ω (L₁ L) ∧ te_edge_laws Ω (L₂ L) := by
  have h₁ (x X : ℂ) (hp : (x,X) ∈ Ω) :
      L₁ L (x+period) (X+period) = L₁ L x X ∧
      L₁ L (conj x) (conj X) = conj (L₁ L x X) := by
    exact te_slice_laws gen
      (fun u => (u,X)) (fun u => (u,X+period))
      (fun u => (u,conj X)) x hp
      (by fun_prop) (fun _ => rfl) (fun _ => rfl)
  have h₂ (x X : ℂ) (hp : (x,X) ∈ Ω) :
      L₂ L (x+period) (X+period) = L₂ L x X ∧
      L₂ L (conj x) (conj X) = conj (L₂ L x X) := by
    exact te_slice_laws gen
      (fun u => (x,u)) (fun u => (x+period,u))
      (fun u => (conj x,u)) X hp
      (by fun_prop) (fun _ => rfl) (fun _ => rfl)
  refine ⟨⟨?_, fun x X hp => (h₁ x X hp).1,
      fun x X hp => (h₁ x X hp).2⟩,
    ⟨?_, fun x X hp => (h₂ x X hp).1,
      fun x X hp => (h₂ x X hp).2⟩⟩
  · refine te_partial_analytic gen (L₁ L) (1,0) ?_
    rintro ⟨x,X⟩ hp
    exact (Phase.partials_at (L := L) (x := x) (z := X)
      (gen.holomorphic (x,X) hp).differentiableAt).1
  · refine te_partial_analytic gen (L₂ L) (0,1) ?_
    rintro ⟨x,X⟩ hp
    exact (Phase.partials_at (L := L) (x := x) (z := X)
      (gen.holomorphic (x,X) hp).differentiableAt).2

private lemma te_patch_data
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r' < r) :
    AnalyticOnNhd ℂ (Function.uncurry V) (closedBox α r' d) ∧
    (∀ z ∈ closedBox α r' d, V (z.1+period) z.2 = V z.1 z.2 + period) ∧
    (∀ z ∈ closedBox α r' d, V (conj z.1) (conj z.2) = conj (V z.1 z.2)) ∧
    Raw α r' d (Joint.slope V) ∧
    (∀ y t : ℂ, (y,t) ∈ closedBox α r' d →
      (y+t,t) ∈ closedBox α r' d → (V y t,V (y+t) t) ∈ Ω) := by
  have ps : Patch L Ω γ S V α r' d a M := p.shrink hr.le le_rfl
  refine ⟨ps.lift.analytic, ps.lift.degree, ps.lift.real,
    slope_field hr p.lift, ?_⟩
  intro y t hy hyt
  have hzero : ‖(y+t)-(y+t)‖ ≤ 2*a := by
    rw [sub_self, norm_zero]
    exact mul_nonneg (by norm_num) ha
  exact (ps.edge (y,t) hy (y+t) hyt.1 hzero).1

private lemma te_edges
    (he : ∀ y t : ℂ, (y,t) ∈ closedBox α r' d →
      (y+t,t) ∈ closedBox α r' d → (V y t,V (y+t) t) ∈ Ω)
    {y t : ℂ} (hz : (y,t) ∈ box α r' d 1) :
    (V y t,V (y+t) t) ∈ Ω ∧ (V (y-t) t,V y t) ∈ Ω := by
  obtain ⟨h0, hp, hm⟩ := te_points hz
  refine ⟨he y t h0 hp, ?_⟩
  have hback : (y-t+t,t) ∈ closedBox α r' d := by
    rw [sub_add_cancel]
    exact h0
  simpa only [sub_add_cancel] using he (y-t) t hm hback

private lemma te_eqn_regular
    (hv : AnalyticOnNhd ℂ (Function.uncurry V) (closedBox α r' d))
    (hper : ∀ z ∈ closedBox α r' d, V (z.1+period) z.2 = V z.1 z.2 + period)
    (hreal : ∀ z ∈ closedBox α r' d,
      V (conj z.1) (conj z.2) = conj (V z.1 z.2))
    (he : ∀ y t : ℂ, (y,t) ∈ closedBox α r' d →
      (y+t,t) ∈ closedBox α r' d → (V y t,V (y+t) t) ∈ Ω)
    (h₁ : te_edge_laws Ω (L₁ L)) (h₂ : te_edge_laws Ω (L₂ L)) :
    Regular α r' d 1 (Jet.eqn L V) := by
  obtain ⟨ha₁, hp₁, hc₁⟩ := h₁
  obtain ⟨ha₂, hp₂, hc₂⟩ := h₂
  constructor
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0, hp, hm⟩ := te_points hz
    obtain ⟨ef, eb⟩ := te_edges he hz
    obtain ⟨sp, sm⟩ := te_shifts (y,t)
    have ac := hv (y,t) h0
    have ap : AnalyticAt ℂ (fun w : ComplexPlane => V (w.1+w.2) w.2) (y,t) :=
      te_comp sp (hv (y+t,t) hp)
    have am : AnalyticAt ℂ (fun w : ComplexPlane => V (w.1-w.2) w.2) (y,t) :=
      te_comp sm (hv (y-t,t) hm)
    have af := te_comp (te_pair ac ap) (ha₁ _ ef)
    have ab := te_comp (te_pair am ac) (ha₂ _ eb)
    exact af.add ab
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0, hp, hm⟩ := te_points hz
    obtain ⟨ef, eb⟩ := te_edges he hz
    have per (u : ℂ) (hu : (u,t) ∈ closedBox α r' d) :
        V (u+period) t = V u t + period :=
      hper (u,t) hu
    change Jet.eqn L V (y+period) t = Jet.eqn L V y t
    unfold Jet.eqn
    rw [show y+(period:ℂ)+t = y+t+period by abel,
        show y+(period:ℂ)-t = y-t+period by abel,
        per y h0, per (y+t) hp, per (y-t) hm,
        hp₁ _ _ ef, hp₂ _ _ eb]
  · rintro ⟨y,t⟩ hz
    obtain ⟨h0, hp, hm⟩ := te_points hz
    obtain ⟨ef, eb⟩ := te_edges he hz
    have realV (u : ℂ) (hu : (u,t) ∈ closedBox α r' d) :
        V (conj u) (conj t) = conj (V u t) :=
      hreal (u,t) hu
    change Jet.eqn L V (conj y) (conj t) = conj (Jet.eqn L V y t)
    unfold Jet.eqn
    rw [← map_add, ← map_sub, realV y h0, realV (y+t) hp,
        realV (y-t) hm, hc₁ _ _ ef, hc₂ _ _ eb, map_add]

private lemma te_weighted
    (hs : Raw α r' d (Joint.slope V))
    (hq : Regular α r' d 1 (Jet.eqn L V)) :
    Regular α r' d 1 (Jet.E L V) := by
  have hform : Jet.E L V =
      fun y t => Joint.slope V y t * Jet.eqn L V y t := by
    funext y t
    rfl
  rw [hform]
  constructor
  · intro z hz
    exact (hs.an z (te_points hz).1).mul (hq.an z hz)
  · intro z hz
    change Joint.slope V (z.1+period) z.2 * Jet.eqn L V (z.1+period) z.2 =
      Joint.slope V z.1 z.2 * Jet.eqn L V z.1 z.2
    rw [hs.period_eq z (te_points hz).1, hq.per z hz]
  · intro z hz
    change Joint.slope V (conj z.1) (conj z.2) *
        Jet.eqn L V (conj z.1) (conj z.2) =
      conj (Joint.slope V z.1 z.2 * Jet.eqn L V z.1 z.2)
    rw [hs.real z (te_points hz).1, hq.real z hz, map_mul]

theorem euler_regular (gen : Generating F U Ω L)
    (p : Patch L Ω γ S V α r d a M) (ha : 0 ≤ a) (hd : 0 ≤ d) (hr : r' < r) :
    Regular α r' d 1 (Jet.E L V) := by
  obtain ⟨hv, hp, hc, hs, he⟩ := te_patch_data p ha hd hr
  obtain ⟨h₁, h₂⟩ := te_partials gen
  exact te_weighted hs (te_eqn_regular hv hp hc he h₁ h₂)

end Tilt

end TwistBand
