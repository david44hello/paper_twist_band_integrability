-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ContDiff
namespace TwistBand

private lemma analytic_local_right_inverse
    {f : Plane → Plane} {a : Plane} {e : Plane ≃L[ℝ] Plane}
    (ha : AnalyticAt ℝ f a)
    (hd : HasFDerivAt f (e : Plane →L[ℝ] Plane) a) :
    ∃ G : Plane → Plane, AnalyticAt ℝ G (f a) ∧
      ∀ᶠ z in 𝓝 (f a), f (G z) = z := by
  have hc : ContDiffAt ℝ ω f a := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by
    intro h
    cases h
  exact ⟨hc.localInverse hd hn, (hc.to_localInverse hd hn).analyticAt,
    (hc.hasStrictFDerivAt' hd hn).eventually_right_inverse⟩

private lemma triangular_injective (L : Plane →L[ℝ] ℝ)
    (hne : L (1, 0) ≠ 0) :
    Function.Injective (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  intro u v huv
  have h₁ : L u = L v := congrArg Prod.fst huv
  have h₂ := congrArg Prod.snd huv
  change u.2 = v.2 at h₂
  have hdiff : (u.1 - v.1) • ((1, 0) : Plane) = u - v := by
    apply Prod.ext <;> simp [h₂]
  have heq := congrArg L hdiff
  rw [map_smul, map_sub, h₁, sub_self, smul_eq_mul] at heq
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hne)) h₂

private lemma triangular_local_right_inverse
    {g : Plane → ℝ} {y t : ℝ}
    (ha : AnalyticAt ℝ g (y, t))
    (hp : 0 < deriv (fun x => g (x, t)) y) :
    ∃ G : Plane → Plane, AnalyticAt ℝ G (g (y, t), t) ∧
      ∀ᶠ z in 𝓝 (g (y, t), t), (g (G z), (G z).2) = z := by
  let f : Plane → Plane := fun z => (g z, z.2)
  let L : Plane →L[ℝ] ℝ := fderiv ℝ g (y, t)
  let M : Plane →L[ℝ] Plane := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hg : HasFDerivAt g L (y, t) :=
    ha.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ => (x, t)) ((1, 0) : Plane) y := by
    exact (hasDerivAt_id' y).prodMk (hasDerivAt_const y t)
  have hdline : HasDerivAt (fun x => g (x, t)) (L (1, 0)) y :=
    hg.comp_hasDerivAt y hline
  have hne : L (1, 0) ≠ 0 := by
    rw [← hdline.deriv]
    exact hp.ne'
  have hinj : Function.Injective M := triangular_injective L hne
  have hbij : Function.Bijective M.toLinearMap := by
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.injective_iff_surjective]
    exact hinj
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective M.toLinearMap hbij).toContinuousLinearEquiv
  have hsnd : AnalyticAt ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t) := by
    apply ContinuousLinearMap.analyticAt
  have hf : AnalyticAt ℝ f (y, t) := by
    first
    | exact ha.prodMk hsnd
    | exact ha.prod hsnd
  have hdsnd : HasFDerivAt (@Prod.snd ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (y, t) := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hM : HasFDerivAt f M (y, t) := by
    exact hg.prodMk hdsnd
  have he : HasFDerivAt f (e : Plane →L[ℝ] Plane) (y, t) := hM
  exact analytic_local_right_inverse hf he

theorem phase_at_zero {Φ : Plane → Plane} {T : Set ℝ} (ho : IsOpen T)
    (ha : AnalyticOnNhd ℝ Φ (cylinder T)) (hs : ∀ t ∈ T, ∀ y, 0 < deriv (chartBase Φ t) y)
    (onto : ∀ t ∈ T, Function.Surjective (chartBase Φ t)) :
    ∃ w : ℝ → ℝ, AnalyticOnNhd ℝ w T ∧ ∀ t ∈ T, chartBase Φ t (w t) = 0 := by
  classical
  let w : ℝ → ℝ := fun t => Function.invFun (chartBase Φ t) 0
  have hw : ∀ t ∈ T, chartBase Φ t (w t) = 0 := by
    intro t ht
    exact Function.rightInverse_invFun (onto t ht) 0
  refine ⟨w, ?_, hw⟩
  intro t ht
  let g : Plane → ℝ := fun z => (Φ z).1
  have hΦ : AnalyticAt ℝ Φ (w t, t) := ha (w t, t) ht
  have hfst : AnalyticAt ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (Φ (w t, t)) := by
    apply ContinuousLinearMap.analyticAt
  have hg : AnalyticAt ℝ g (w t, t) := hfst.comp hΦ
  have hp : 0 < deriv (fun x => g (x, t)) (w t) := hs t ht (w t)
  obtain ⟨G, hG, hr⟩ := triangular_local_right_inverse hg hp
  have hzero : g (w t, t) = 0 := hw t ht
  rw [hzero] at hG hr
  have hi : AnalyticAt ℝ (fun s : ℝ => ((0 : ℝ), s)) t := by
    change AnalyticAt ℝ (ContinuousLinearMap.inr ℝ ℝ ℝ) t
    apply ContinuousLinearMap.analyticAt
  have hproj : AnalyticAt ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (G (0, t)) := by
    apply ContinuousLinearMap.analyticAt
  have hlocal : AnalyticAt ℝ (fun s : ℝ => (G (0, s)).1) t :=
    (hproj.comp hG).comp hi
  have hr' : ∀ᶠ s in 𝓝 t, (g (G (0, s)), (G (0, s)).2) = (0, s) :=
    hi.continuousAt.tendsto.eventually hr
  have heq : (fun s : ℝ => (G (0, s)).1) =ᶠ[𝓝 t] w := by
    filter_upwards [ho.mem_nhds ht, hr'] with s hsT hz
    have hz₂ : (G (0, s)).2 = s := congrArg Prod.snd hz
    have hz₁ : chartBase Φ (G (0, s)).2 (G (0, s)).1 = 0 :=
      congrArg Prod.fst hz
    rw [hz₂] at hz₁
    have hm : StrictMono (chartBase Φ s) :=
      strictMono_of_deriv_pos (hs s hsT)
    exact hm.injective (hz₁.trans (hw s hsT).symm)
  exact hlocal.congr heq

end TwistBand
