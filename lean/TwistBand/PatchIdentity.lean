-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TwistBand.RealBranch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

private lemma patch_dist_re_le (w : ℂ) (x : ℝ) :
    dist w.re x ≤ dist w (x : ℂ) := by
  rw [Real.dist_eq, dist_eq_norm]
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (w - (x : ℂ))

private lemma patch_embed_iff {A : Set Plane} {f : Plane → ℝ} (P : Patch A f)
    (p : Plane) : embed p ∈ P.set ↔ p ∈ Metric.ball P.x P.r := by
  change dist (embed p) (embed P.x) < P.r ↔ dist p P.x < P.r
  have hd : dist (embed p) (embed P.x) = dist p P.x := by
    change max (dist (p.1 : ℂ) (P.x.1 : ℂ)) (dist (p.2 : ℂ) (P.x.2 : ℂ)) =
      max (dist p.1 P.x.1) (dist p.2 P.x.2)
    simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
  rw [hd]

private lemma patch_re_mem {A : Set Plane} {f : Plane → ℝ} (P : Patch A f)
    (z : ComplexPlane) (hz : z ∈ P.set) :
    embed (z.1.re, z.2.re) ∈ P.set := by
  apply (patch_embed_iff P _).mpr
  change dist z (embed P.x) < P.r at hz
  change dist (z.1.re, z.2.re) P.x < P.r
  refine lt_of_le_of_lt ?_ hz
  change max (dist z.1.re P.x.1) (dist z.2.re P.x.2) ≤
    max (dist z.1 (P.x.1 : ℂ)) (dist z.2 (P.x.2 : ℂ))
  exact max_le_max (patch_dist_re_le z.1 P.x.1) (patch_dist_re_le z.2 P.x.2)

private lemma patch_line_convex (c d : ComplexPlane) {U : Set ComplexPlane}
    (hU : Convex ℝ U) :
    Convex ℝ ((fun w : ℂ => c + w • d) ⁻¹' U) := by
  intro x hx y hy a b ha hb hab
  change c + (a • x + b • y) • d ∈ U
  have heq : c + (a • x + b • y) • d =
      a • (c + x • d) + b • (c + y • d) := by
    calc
      c + (a • x + b • y) • d =
          (a • c + b • c) + (a • (x • d) + b • (y • d)) := by
            rw [← add_smul, hab, one_smul, add_smul, smul_assoc, smul_assoc]
      _ = a • (c + x • d) + b • (c + y • d) := by
            rw [smul_add, smul_add]
            abel
  rw [heq]
  exact hU (show c + x • d ∈ U from hx) (show c + y • d ∈ U from hy) ha hb hab

private lemma patch_frequently_eq {S : Set ℂ} {g h : ℂ → ℂ}
    (hS : S ∈ 𝓝 (0 : ℂ))
    (heq : ∀ t : ℝ, (t : ℂ) ∈ S → g t = h t) :
    ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = h w := by
  intro hn
  have hn' : {w : ℂ | w ≠ 0 → g w ≠ h w} ∈ 𝓝 (0 : ℂ) := by
    change ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ({0} : Set ℂ)ᶜ → g w ≠ h w
    exact eventually_nhdsWithin_iff.mp hn
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hn')
  have hsmall : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (half_pos hε).ne'
  have hm := hsub hsmall
  exact hm.2 hne (heq (ε / 2) hm.1)

theorem patch_agree {A : Set Plane} {f : Plane → ℝ} (P Q : Patch A f)
    (z : ComplexPlane) (hp : z ∈ P.set) (hq : z ∈ Q.set) : P.L z = Q.L z := by
  let p : Plane := (z.1.re, z.2.re)
  let q : Plane := (z.1.im, z.2.im)
  let line : ℂ → ComplexPlane := fun w => embed p + w • embed q
  let S : Set ℂ := line ⁻¹' (P.set ∩ Q.set)
  have hline : Differentiable ℂ line := by
    unfold line
    fun_prop
  have hopen : IsOpen S := by
    have hu : IsOpen (P.set ∩ Q.set) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    exact hu.preimage hline.continuous
  have hconv : Convex ℝ S := by
    have hu : Convex ℝ (P.set ∩ Q.set) :=
      (convex_ball (embed P.x) P.r).inter (convex_ball (embed Q.x) Q.r)
    exact patch_line_convex (embed p) (embed q) hu
  have hzero : (0 : ℂ) ∈ S := by
    change embed p + (0 : ℂ) • embed q ∈ P.set ∩ Q.set
    rw [zero_smul, add_zero]
    exact ⟨patch_re_mem P z hp, patch_re_mem Q z hq⟩
  have hlineI : line Complex.I = z := by
    apply Prod.ext
    · change (z.1.re : ℂ) + Complex.I * (z.1.im : ℂ) = z.1
      rw [mul_comm, Complex.re_add_im]
    · change (z.2.re : ℂ) + Complex.I * (z.2.im : ℂ) = z.2
      rw [mul_comm, Complex.re_add_im]
  have hI : Complex.I ∈ S := by
    change line Complex.I ∈ P.set ∩ Q.set
    rw [hlineI]
    exact ⟨hp, hq⟩
  have hanP : AnalyticOnNhd ℂ (P.L ∘ line) S := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro w hw
    have hm : line w ∈ P.set ∩ Q.set := hw
    exact ((P.an (line w) hm.1).differentiableAt.comp w
      (hline w)).differentiableWithinAt
  have hanQ : AnalyticOnNhd ℂ (Q.L ∘ line) S := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro w hw
    have hm : line w ∈ P.set ∩ Q.set := hw
    exact ((Q.an (line w) hm.2).differentiableAt.comp w
      (hline w)).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (P.L ∘ line) w = (Q.L ∘ line) w := by
    apply patch_frequently_eq (hopen.mem_nhds hzero)
    intro t ht
    let r : Plane := (p.1 + t * q.1, p.2 + t * q.2)
    have hr : line (t : ℂ) = embed r := by
      apply Prod.ext
      · change (p.1 : ℂ) + (t : ℂ) * (q.1 : ℂ) =
          ((p.1 + t * q.1 : ℝ) : ℂ)
        rw [Complex.ofReal_add, Complex.ofReal_mul]
      · change (p.2 : ℂ) + (t : ℂ) * (q.2 : ℂ) =
          ((p.2 + t * q.2 : ℝ) : ℂ)
        rw [Complex.ofReal_add, Complex.ofReal_mul]
    change line (t : ℂ) ∈ P.set ∩ Q.set at ht
    change P.L (line (t : ℂ)) = Q.L (line (t : ℂ))
    rw [hr] at ht ⊢
    exact (P.eq r ((patch_embed_iff P r).mp ht.1)).trans
      (Q.eq r ((patch_embed_iff Q r).mp ht.2)).symm
  have hagree : EqOn (P.L ∘ line) (Q.L ∘ line) S :=
    hanP.eqOn_of_preconnected_of_frequently_eq hanQ hconv.isPreconnected hzero hfreq
  simpa only [Function.comp_apply, hlineI] using hagree hI

end TwistBand
