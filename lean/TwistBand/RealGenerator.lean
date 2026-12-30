-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TwistBand.RealBranch
public import TwistBand.LocalGeneratorReal

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

private lemma generator_curve {f : Plane → ℝ} {x p : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt x a t) (hp : HasDerivAt p b t)
    (hf : DifferentiableAt ℝ f (x t, p t)) :
    HasDerivAt (fun u => f (x u, p u))
      (fderiv ℝ f (x t, p t) (a, b)) t := by
  have hc : HasDerivAt (fun u => (x u, p u)) (a, b) t :=
    hx.prodMk hp
  exact hf.hasFDerivAt.comp_hasDerivAt t hc

private lemma generator_differential {f : Plane → ℝ} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (a b : ℝ) :
    fderiv ℝ f z (a, b) = a * dx f z + b * dp f z := by
  have hx : dx f z = fderiv ℝ f z (1, 0) :=
    (generator_curve (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2) hf).deriv
  have hp : dp f z = fderiv ℝ f z (0, 1) :=
    (generator_curve (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2) hf).deriv
  have hv : ((a, b) : Plane) =
      a • ((1, 0) : Plane) + b • ((0, 1) : Plane) := by
    ext <;> simp
  rw [hx, hp, hv]
  simp only [map_add, map_smul, smul_eq_mul]

private lemma generator_along {F : Plane → Plane} {W : Set Plane}
    {f S : Plane → ℝ}
    (hw : IsOpen W) (he : ∀ z ∈ W, f (toPair F z) = S z)
    {x p : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt x a t) (hp : HasDerivAt p b t)
    (hz : (x t, p t) ∈ W)
    (hF : DifferentiableAt ℝ F (x t, p t))
    (hf : DifferentiableAt ℝ f (toPair F (x t, p t))) :
    deriv (fun u => S (x u, p u)) t =
      a * dx f (toPair F (x t, p t)) +
      deriv (fun u => (F (x u, p u)).1) t * dp f (toPair F (x t, p t)) := by
  have hX : DifferentiableAt ℝ (Prod.fst ∘ F) (x t, p t) :=
    hF.fst
  have hX' : HasDerivAt (fun u => (F (x u, p u)).1)
      (deriv (fun u => (F (x u, p u)).1) t) t :=
    (generator_curve hx hp hX).differentiableAt.hasDerivAt
  have hu : Tendsto (fun u => (x u, p u)) (𝓝 t) (𝓝 (x t, p t)) :=
    (hx.prodMk hp).continuousAt
  have hn : ∀ᶠ u in 𝓝 t, (x u, p u) ∈ W :=
    hu (hw.mem_nhds hz)
  have he' : (fun u => S (x u, p u)) =ᶠ[𝓝 t]
      (fun u => f (x u, (F (x u, p u)).1)) := by
    filter_upwards [hn] with u hu'
    exact (he _ hu').symm
  have hc := generator_curve hx hX' hf
  exact (hc.congr_of_eventuallyEq he').deriv.trans
    (generator_differential hf _ _)

private lemma generator_pullback {F : Plane → Plane} {W : Set Plane}
    {f S : Plane → ℝ} {z : Plane}
    (hw : IsOpen W) (hz : z ∈ W)
    (hF : DifferentiableAt ℝ F z)
    (hf : DifferentiableAt ℝ f (toPair F z))
    (he : ∀ w ∈ W, f (toPair F w) = S w) :
    dx S z = dx f (toPair F z) +
      dx (Prod.fst ∘ F) z * dp f (toPair F z) ∧
    dp S z = dp (Prod.fst ∘ F) z * dp f (toPair F z) := by
  constructor
  · have e : dx S z = 1 * dx f (toPair F z) +
        dx (Prod.fst ∘ F) z * dp f (toPair F z) :=
      generator_along hw he (hasDerivAt_id z.1)
        (hasDerivAt_const z.1 z.2) hz hF hf
    simpa only [one_mul] using e
  · have e : dp S z = 0 * dx f (toPair F z) +
        dp (Prod.fst ∘ F) z * dp f (toPair F z) :=
      generator_along hw he (hasDerivAt_const z.2 z.1)
        (hasDerivAt_id z.2) hz hF hf
    simpa only [zero_mul, zero_add] using e

private lemma generator_deck {F : Plane → Plane} {W : Set Plane}
    (h : Twist F W) (z : Plane) (hz : z ∈ W) :
    toPair F (z.1 + period, z.2) = deck (toPair F z) := by
  change (z.1 + period, (F (z.1 + period, z.2)).1) =
    (z.1 + period, (F z).1 + period)
  rw [h.equivariant z hz]

private lemma generator_deck_mem {F : Plane → Plane} {W : Set Plane}
    (h : Twist F W) (p : Plane) :
    deck p ∈ toPair F '' W ↔ p ∈ toPair F '' W := by
  constructor
  · rintro ⟨z, hz, he⟩
    let w : Plane := (z.1 - period, z.2)
    have hwz : (w.1 + period, w.2) = z := by
      simp [w]
    have hw : w ∈ W := by
      apply (h.periodic w).mp
      rw [hwz]
      exact hz
    refine ⟨w, hw, ?_⟩
    have hd : deck (toPair F w) = deck p := by
      rw [← generator_deck h w hw, hwz, he]
    have h₁ : (toPair F w).1 + period = p.1 + period :=
      congrArg Prod.fst hd
    have h₂ : (toPair F w).2 + period = p.2 + period :=
      congrArg Prod.snd hd
    exact Prod.ext (add_right_cancel h₁) (add_right_cancel h₂)
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (h.periodic z).mpr hz, generator_deck h z hz⟩

private lemma generator_equations {F : Plane → Plane} {W : Set Plane}
    {f S : Plane → ℝ} (h : Twist F W)
    (hf : AnalyticOnNhd ℝ f (toPair F '' W))
    (he : ∀ z ∈ W, f (toPair F z) = S z)
    (hs : ∀ z ∈ W,
      S (z.1 + period, z.2) = S z ∧
      dx S z = z.2 - (F z).2 * dx (Prod.fst ∘ F) z ∧
      dp S z = -(F z).2 * dp (Prod.fst ∘ F) z)
    (z : Plane) (hz : z ∈ W) :
    dx f (toPair F z) = z.2 ∧ dp f (toPair F z) = -(F z).2 := by
  have hm : toPair F z ∈ toPair F '' W := ⟨z, hz, rfl⟩
  obtain ⟨h₁, h₂⟩ := generator_pullback h.domain hz
    (h.analytic z hz).differentiableAt (hf _ hm).differentiableAt he
  obtain ⟨_, e₁, e₂⟩ := hs z hz
  have hp : dp f (toPair F z) = -(F z).2 := by
    apply mul_left_cancel₀ (h.positive z hz).ne'
    exact h₂.symm.trans (e₂.trans (mul_comm _ _))
  refine ⟨?_, hp⟩
  rw [hp] at h₁
  linear_combination e₁ - h₁

private lemma generator_positive {F G : Plane → Plane} {W : Set Plane}
    {f : Plane → ℝ} (h : Twist F W)
    (ho : IsOpen (toPair F '' W))
    (hG : AnalyticOnNhd ℝ G (toPair F '' W))
    (hl : ∀ z ∈ W, G (toPair F z) = z)
    (he : ∀ z ∈ W, dx f (toPair F z) = z.2)
    (z : Plane) (hz : z ∈ W) :
    0 < dp (dx f) (toPair F z) := by
  have hm : toPair F z ∈ toPair F '' W := ⟨z, hz, rfl⟩
  have heq : dx f =ᶠ[𝓝 (toPair F z)] (fun p => (G p).2) := by
    filter_upwards [ho.mem_nhds hm] with p hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact (he w hw).trans (congrArg Prod.snd (hl w hw)).symm
  have hg : DifferentiableAt ℝ (fun p => (G p).2) (toPair F z) :=
    (hG _ hm).differentiableAt.snd
  have hd : DifferentiableAt ℝ (dx f) (toPair F z) :=
    (hg.hasFDerivAt.congr_of_eventuallyEq heq).differentiableAt
  have hi : dp (Prod.snd : Plane → ℝ) z =
      dp (Prod.fst ∘ F) z * dp (dx f) (toPair F z) :=
    (generator_pullback (S := (Prod.snd : Plane → ℝ)) h.domain hz
      (h.analytic z hz).differentiableAt hd he).2
  have h₁ : dp (Prod.snd : Plane → ℝ) z = 1 :=
    (hasDerivAt_id z.2).deriv
  rw [h₁] at hi
  apply lt_of_not_ge
  intro hn
  have hle := mul_nonpos_of_nonneg_of_nonpos (h.positive z hz).le hn
  linarith only [hi, hle]

theorem real_generator {F : Plane → Plane} {W : Set Plane} (h : Twist F W) (tw : IsVerticalTwist F W) :
    ∃ A f, RealData F W A f := by
  obtain ⟨ho, _, G, hG, hl, _⟩ := analytic_twist_projection h tw
  obtain ⟨S, hS, hs⟩ := h.exactness
  let f : Plane → ℝ := S ∘ G
  have hleft : ∀ z ∈ W, G (toPair F z) = z := by
    intro z hz
    exact hl hz
  have hmem : ∀ z ∈ W, toPair F z ∈ toPair F '' W := by
    intro z hz
    exact ⟨z, hz, rfl⟩
  have he : ∀ z ∈ W, f (toPair F z) = S z := by
    intro z hz
    exact congrArg S (hleft z hz)
  have hf : AnalyticOnNhd ℝ f (toPair F '' W) := by
    rintro _ ⟨z, hz, rfl⟩
    have hm : G (toPair F z) ∈ W := by
      rw [hleft z hz]
      exact hz
    exact (hS _ hm).comp (hG _ (hmem z hz))
  have hd : ∀ z ∈ W,
      dx f (toPair F z) = z.2 ∧ dp f (toPair F z) = -(F z).2 :=
    generator_equations h hf he hs
  refine ⟨toPair F '' W, f, ho, generator_deck_mem h, hf, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← generator_deck h z hz, he _ ((h.periodic z).mpr hz), he z hz]
    exact (hs z hz).1
  · intro z hz
    exact ⟨hmem z hz, (hd z hz).1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact generator_positive h ho hG hleft (fun w hw => (hd w hw).1) z hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [(hd z hz).1, (hd z hz).2, neg_neg]
    exact ⟨hz, rfl⟩

end TwistBand
