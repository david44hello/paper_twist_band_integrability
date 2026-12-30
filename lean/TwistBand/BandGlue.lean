-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.BandGlue

/-- Irrational steps in the radians convention of the paper are dense.
Division by the nonzero period is a homeomorphism of the real line. -/
theorem dense_irrational_steps :
    Dense {t : ℝ | Irrational (t / period)} := by
  have hp : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hdiv : IsOpenMap (fun t : ℝ => t / period) := by
    simp only [div_eq_mul_inv]
    exact (Homeomorph.mulRight₀ (period⁻¹) (inv_ne_zero hp)).isOpenMap
  exact dense_irrational.preimage hdiv

/-- Agreement at irrational steps determines continuous maps on any
open subset of the parameter plane. In particular, this applies to
the intersection of two chart domains. -/
theorem eqOn_of_irrational_steps
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {D : Set Plane} {f g : Plane → Y}
    (hD : IsOpen D)
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (heq : ∀ z ∈ D, Irrational (z.2 / period) → f z = g z) :
    EqOn f g D := by
  have hd : Dense ((univ : Set ℝ) ×ˢ {t : ℝ | Irrational (t / period)}) :=
    dense_univ.prod dense_irrational_steps
  refine Set.EqOn.of_subset_closure ?_ hf hg inter_subset_left
    (hd.open_subset_closure_inter hD)
  intro z hz
  exact heq z hz.1 hz.2.2

/-- Analytic gluing for Corollary 1.2.

The step domains may be arbitrary open sets. The compatibility
hypothesis is precisely the agreement supplied by normalized
uniqueness on irrational leaves.

The conclusion gives analyticity at every point above the covered
set and agreement on every entire chart domain. Taking `E = Plane`
gives the chart version, and `E = ℝ` gives the scalar version. -/
theorem exists_analytic_gluing
    {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ}
    (I : ι → Set ℝ) (f : ι → Plane → E)
    (hI : ∀ i, IsOpen (I i))
    (hcover : U ⊆ ⋃ i, I i)
    (ha : ∀ i, AnalyticOn ℝ (f i) (univ ×ˢ I i))
    (hagree : ∀ (i j : ι) (y t : ℝ),
      t ∈ I i → t ∈ I j → Irrational (t / period) →
      f i (y, t) = f j (y, t)) :
    ∃ F : Plane → E,
      AnalyticOnNhd ℝ F (univ ×ˢ U) ∧
      ∀ i, EqOn F (f i) (univ ×ˢ I i) := by
  classical
  let D : ι → Set Plane := fun i => univ ×ˢ I i
  have hD (i : ι) : IsOpen (D i) :=
    isOpen_univ.prod (hI i)
  have hcont (i : ι) : ContinuousOn (f i) (D i) :=
    (ha i).continuousOn

  -- First extend the normalized agreement to all steps on each overlap.
  have hover (i j : ι) : EqOn (f i) (f j) (D i ∩ D j) := by
    refine eqOn_of_irrational_steps ((hD i).inter (hD j))
      ((hcont i).mono inter_subset_left)
      ((hcont j).mono inter_subset_right) ?_
    rintro ⟨y, t⟩ hz ht
    exact hagree i j y t hz.1.2 hz.2.2 ht

  -- At a covered point every available chart gives the same value.
  -- Outside the union of the domains the value may be chosen freely.
  have hpoint (z : Plane) :
      ∃ v : E, ∀ i, z ∈ D i → v = f i z := by
    by_cases hz : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := hz
      refine ⟨f i z, ?_⟩
      intro j hj
      exact hover i j ⟨hi, hj⟩
    · exact ⟨0, fun i hi => (hz ⟨i, hi⟩).elim⟩

  choose F hF using hpoint
  have hrestrict (i : ι) : EqOn F (f i) (D i) := by
    intro z hz
    exact hF z i hz

  -- Every covered point has an open neighborhood on which F agrees
  -- identically with one analytic chart.
  refine ⟨F, ?_, hrestrict⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz.2)
  have hzi : z ∈ D i := ⟨hz.1, hi⟩
  exact AnalyticOn.analyticAt ((hD i).mem_nhds hzi)
    ((ha i).congr (hrestrict i))

/-- The plane-valued chart on a band covered by open step intervals.
Both real coordinate functions of the glued chart are analytic.
The agreement with the local charts includes every rational step. -/
theorem exists_glued_chart
    {ι : Type*} {U : Set ℝ}
    (a b : ι → ℝ) (Φ : ι → Plane → Plane)
    (hcover : U ⊆ ⋃ i, Ioo (a i) (b i))
    (hΦ : ∀ i, AnalyticOnNhd ℝ (Φ i)
      (univ ×ˢ Ioo (a i) (b i)))
    (hagree : ∀ (i j : ι) (y t : ℝ),
      t ∈ Ioo (a i) (b i) → t ∈ Ioo (a j) (b j) →
      Irrational (t / period) → Φ i (y, t) = Φ j (y, t)) :
    ∃ Ψ : Plane → Plane,
      AnalyticOnNhd ℝ Ψ (univ ×ˢ U) ∧
      AnalyticOnNhd ℝ (Prod.fst ∘ Ψ) (univ ×ˢ U) ∧
      AnalyticOnNhd ℝ (Prod.snd ∘ Ψ) (univ ×ˢ U) ∧
      ∀ (i : ι) (y t : ℝ),
        t ∈ Ioo (a i) (b i) → Ψ (y, t) = Φ i (y, t) := by
  obtain ⟨Ψ, hΨ, hrestrict⟩ :=
    exists_analytic_gluing (fun i => Ioo (a i) (b i)) Φ
      (fun _ => isOpen_Ioo) hcover
      (fun i => (hΦ i).analyticOn) hagree
  refine ⟨Ψ, hΨ, ?_, ?_, ?_⟩
  · exact AnalyticOnNhd.comp' analyticOnNhd_fst hΨ
  · exact AnalyticOnNhd.comp' analyticOnNhd_snd hΨ
  · intro i y t ht
    exact hrestrict i
      (show (y, t) ∈ (univ : Set ℝ) ×ˢ Ioo (a i) (b i) from
        ⟨mem_univ y, ht⟩)

/-- Any two gluings with the prescribed restrictions agree on the
covered band. No regularity assumption on the gluings is needed. -/
theorem gluing_unique_on_cover
    {ι : Type*} {E : Type*} {U : Set ℝ}
    (I : ι → Set ℝ) (f : ι → Plane → E)
    (hcover : U ⊆ ⋃ i, I i)
    {F G : Plane → E}
    (hF : ∀ i, EqOn F (f i) (univ ×ˢ I i))
    (hG : ∀ i, EqOn G (f i) (univ ×ˢ I i)) :
    EqOn F G (univ ×ˢ U) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz.2)
  have hzi : z ∈ (univ : Set ℝ) ×ˢ I i := ⟨hz.1, hi⟩
  exact (hF i hzi).trans (hG i hzi).symm

end TwistBand.BandGlue
