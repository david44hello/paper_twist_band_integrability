-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TwistBand.RealBranch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch
open scoped ComplexConjugate

private theorem patch_conj_mem {A : Set Plane} {f : Plane → ℝ} (P : Patch A f)
    (z : ComplexPlane) (hp : z ∈ P.set) : conjPair z ∈ P.set := by
  have hd (u : ℂ) (t : ℝ) : dist (conj u) (t : ℂ) = dist u (t : ℂ) := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : conj u - (t : ℂ) = conj (u - (t : ℂ)) := by simp
    rw [he, Complex.norm_conj]
  change max (dist (conj z.1) (P.x.1 : ℂ))
    (dist (conj z.2) (P.x.2 : ℂ)) < P.r
  rw [hd, hd]
  exact hp

private theorem patch_real_value {A : Set Plane} {f : Plane → ℝ} (P : Patch A f)
    (p : Plane) (hp : embed p ∈ P.set) :
    P.L (embed p) = conj (P.L (embed p)) := by
  have hd (u v : ℝ) : dist (u : ℂ) (v : ℂ) = dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  have hp' : p ∈ Metric.ball P.x P.r := by
    change max (dist (p.1 : ℂ) (P.x.1 : ℂ))
      (dist (p.2 : ℂ) (P.x.2 : ℂ)) < P.r at hp
    rw [hd, hd] at hp
    exact hp
  rw [P.eq p hp']
  simp

private def patchLine (z : ComplexPlane) (w : ℂ) : ComplexPlane :=
  embed (z.1.re, z.2.re) + w • embed (z.1.im, z.2.im)

private theorem patchLine_I (z : ComplexPlane) :
    patchLine z Complex.I = z := by
  apply Prod.ext
  · change (z.1.re : ℂ) + Complex.I * (z.1.im : ℂ) = z.1
    rw [mul_comm, Complex.re_add_im]
  · change (z.2.re : ℂ) + Complex.I * (z.2.im : ℂ) = z.2
    rw [mul_comm, Complex.re_add_im]

private theorem patchLine_conj (z : ComplexPlane) (w : ℂ) :
    patchLine z (conj w) = conjPair (patchLine z w) := by
  apply Prod.ext
  · change (z.1.re : ℂ) + conj w * (z.1.im : ℂ) =
      conj ((z.1.re : ℂ) + w * (z.1.im : ℂ))
    simp
  · change (z.2.re : ℂ) + conj w * (z.2.im : ℂ) =
      conj ((z.2.re : ℂ) + w * (z.2.im : ℂ))
    simp

private theorem patchLine_real (z : ComplexPlane) (t : ℝ) :
    patchLine z (t : ℂ) =
      embed (z.1.re + t * z.1.im, z.2.re + t * z.2.im) := by
  apply Prod.ext
  · change (z.1.re : ℂ) + (t : ℂ) * (z.1.im : ℂ) =
      ((z.1.re + t * z.1.im : ℝ) : ℂ)
    simp
  · change (z.2.re : ℂ) + (t : ℂ) * (z.2.im : ℂ) =
      ((z.2.re + t * z.2.im : ℝ) : ℂ)
    simp

private theorem patchLine_mix (z : ComplexPlane) (u v : ℂ) (a b : ℝ)
    (hab : a + b = 1) :
    patchLine z (a • u + b • v) =
      a • patchLine z u + b • patchLine z v := by
  let p := embed (z.1.re, z.2.re)
  let q := embed (z.1.im, z.2.im)
  change p + (a • u + b • v) • q =
    a • (p + u • q) + b • (p + v • q)
  rw [add_smul, smul_assoc a u q, smul_assoc b v q,
    smul_add a, smul_add b, add_add_add_comm (a • p) _ (b • p) _,
    ← add_smul a b p, hab, one_smul]

private theorem patch_tendsto_punctured {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}
    (he : Continuous e) (hi : Function.Injective e) (x : X) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(he.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  change y ≠ x at hy
  change e y ≠ e x
  exact fun h => hy (hi h)

private theorem patch_reflected_analytic {D : Set ℂ} {H : ℂ → ℂ}
    (ho : IsOpen D) (hc : ∀ w ∈ D, conj w ∈ D)
    (hH : AnalyticOnNhd ℂ H D) :
    AnalyticOnNhd ℂ (fun w => conj (H (conj w))) D := by
  have hcont : Continuous (fun w : ℂ => conj w) := by fun_prop
  have hinj : Function.Injective (fun w : ℂ => conj w) := by
    intro u v huv
    simpa using congrArg (fun w : ℂ => conj w) huv
  refine DifferentiableOn.analyticOnNhd ?_ ho
  intro w hw
  have hd : HasDerivAt H (deriv H (conj w)) (conj w) :=
    (hH _ (hc w hw)).differentiableAt.hasDerivAt
  have hslope :
      slope (fun v : ℂ => conj (H (conj v))) w =
        (fun v : ℂ => conj v) ∘
          (slope H (conj w) ∘ (fun v : ℂ => conj v)) := by
    funext v
    simp [slope_def_field, map_div₀]
  have hder :
      HasDerivAt (fun v : ℂ => conj (H (conj v)))
        (conj (deriv H (conj w))) w := by
    rw [hasDerivAt_iff_tendsto_slope, hslope]
    exact (hcont.tendsto _).comp
      ((hasDerivAt_iff_tendsto_slope.mp hd).comp
        (patch_tendsto_punctured hcont hinj w))
  exact hder.differentiableAt.differentiableWithinAt

private theorem patch_reflection {D : Set ℂ} {H : ℂ → ℂ}
    (ho : IsOpen D) (hv : Convex ℝ D)
    (hc : ∀ w ∈ D, conj w ∈ D) (hi : Complex.I ∈ D)
    (hH : AnalyticOnNhd ℂ H D)
    (hr : ∀ t : ℝ, (t : ℂ) ∈ D → H (t : ℂ) = conj (H (t : ℂ))) :
    H (conj Complex.I) = conj (H Complex.I) := by
  have hn : -Complex.I ∈ D := by
    simpa using hc _ hi
  have h0 : (0 : ℂ) ∈ D := by
    have hm := hv hi hn
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simpa [smul_neg] using hm
  have hG := patch_reflected_analytic ho hc hH
  have ht : Tendsto (fun t : ℝ => (t : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hcont : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
    have hinj : Function.Injective (fun t : ℝ => (t : ℂ)) := by
      intro x y hxy
      simpa using hxy
    simpa only [Complex.ofReal_zero] using
      patch_tendsto_punctured hcont hinj (0 : ℝ)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), H w = conj (H (conj w)) := by
    intro hne
    have hmem : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ D :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h0)
    obtain ⟨t, htD, htne⟩ := (ht.eventually (hmem.and hne)).exists
    apply htne
    simpa using hr t htD
  have heq : EqOn H (fun w => conj (H (conj w))) D :=
    hH.eqOn_of_preconnected_of_frequently_eq hG hv.isPreconnected h0 hfreq
  simpa using congrArg (fun w : ℂ => conj w) (heq hi).symm

theorem patch_conjugate {A : Set Plane} {f : Plane → ℝ} (P : Patch A f)
    (z : ComplexPlane) (hp : z ∈ P.set) :
    conjPair z ∈ P.set ∧ P.L (conjPair z) = conj (P.L z) := by
  refine ⟨patch_conj_mem P z hp, ?_⟩
  let D : Set ℂ := patchLine z ⁻¹' P.set
  let H : ℂ → ℂ := P.L ∘ patchLine z
  have hl : Differentiable ℂ (patchLine z) := by
    unfold patchLine
    fun_prop
  have ho : IsOpen D := by
    exact Metric.isOpen_ball.preimage hl.continuous
  have hv : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    change patchLine z u ∈ Metric.ball (embed P.x) P.r at hu
    change patchLine z v ∈ Metric.ball (embed P.x) P.r at hv
    change patchLine z (a • u + b • v) ∈ P.set
    rw [patchLine_mix z u v a b hab]
    exact (convex_ball (embed P.x) P.r) hu hv ha hb hab
  have hc : ∀ w ∈ D, conj w ∈ D := by
    intro w hw
    change patchLine z (conj w) ∈ P.set
    rw [patchLine_conj]
    exact patch_conj_mem P (patchLine z w) hw
  have hi : Complex.I ∈ D := by
    change patchLine z Complex.I ∈ P.set
    rw [patchLine_I]
    exact hp
  have hH : AnalyticOnNhd ℂ H D := by
    refine DifferentiableOn.analyticOnNhd ?_ ho
    intro w hw
    exact ((P.an (patchLine z w) hw).differentiableAt.comp w
      (hl w)).differentiableWithinAt
  have hr : ∀ t : ℝ, (t : ℂ) ∈ D → H (t : ℂ) = conj (H (t : ℂ)) := by
    intro t ht
    change patchLine z (t : ℂ) ∈ P.set at ht
    change P.L (patchLine z (t : ℂ)) = conj (P.L (patchLine z (t : ℂ)))
    rw [patchLine_real] at ht ⊢
    exact patch_real_value P _ ht
  have he := patch_reflection ho hv hc hi hH hr
  change P.L (patchLine z (conj Complex.I)) =
    conj (P.L (patchLine z Complex.I)) at he
  rw [patchLine_conj, patchLine_I] at he
  exact he

end TwistBand
