-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RealBranch
public import TwistBand.Complexification

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Branch

private def pairCoords (𝕜 : Type) [NontriviallyNormedField 𝕜] :
    (𝕜 × 𝕜) →L[𝕜] (Fin 2 → 𝕜) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.fst 𝕜 𝕜 𝕜, ContinuousLinearMap.snd 𝕜 𝕜 𝕜]

private def realPair : (Fin 2 → ℝ) →L[ℝ] Plane :=
  let e : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
    fun i => ContinuousLinearMap.proj i
  (e 0).prod (e 1)

private lemma realPair_pairCoords (x : Plane) :
    realPair (pairCoords ℝ x) = x := by
  rfl

private lemma pairCoords_embed (x : Plane) :
    pairCoords ℂ (embed x) = ofRealPi (pairCoords ℝ x) := by
  funext i
  fin_cases i <;> rfl

private lemma pairCoords_mem_ball {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {x y : 𝕜 × 𝕜} {r : ℝ} (hr : 0 < r) (hy : y ∈ Metric.ball x r) :
    pairCoords 𝕜 y ∈ Metric.ball (pairCoords 𝕜 x) r := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hy
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  fin_cases i
  · exact hy.1
  · exact hy.2

theorem local_complex_patches {A : Set Plane} {f : Plane → ℝ}
    (ho : IsOpen A) (ha : AnalyticOnNhd ℝ f A) (x : Plane) (hx : x ∈ A) :
    ∃ P : Patch A f, P.x = x := by
  have hf : AnalyticAt ℝ (f ∘ realPair) (pairCoords ℝ x) := by
    apply AnalyticAt.comp
    · rw [realPair_pairCoords]
      exact ha x hx
    · apply ContinuousLinearMap.analyticAt
  have hg : AnalyticAt ℝ (Complex.ofRealCLM ∘ (f ∘ realPair))
      (pairCoords ℝ x) := by
    apply AnalyticAt.comp
    · apply ContinuousLinearMap.analyticAt
    · exact hf
  obtain ⟨r, G, hr, hG, heq⟩ :=
    PaperLib.Analysis.Analytic.exists_complexification_of_analyticAt hg
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨⟨x, min s r, G ∘ pairCoords ℂ, lt_min hs hr, ?_, ?_, ?_⟩, rfl⟩
  · intro p hp
    exact hsub (Metric.ball_subset_ball (min_le_left s r) hp)
  · intro z hz
    have hz' : z ∈ Metric.ball (embed x) r :=
      Metric.ball_subset_ball (min_le_right s r) hz
    have hmem : pairCoords ℂ z ∈ Metric.ball (ofRealPi (pairCoords ℝ x)) r := by
      rw [← pairCoords_embed]
      exact pairCoords_mem_ball hr hz'
    apply AnalyticAt.comp
    · exact hG _ hmem
    · apply ContinuousLinearMap.analyticAt
  · intro p hp
    have hp' : p ∈ Metric.ball x r :=
      Metric.ball_subset_ball (min_le_right s r) hp
    change G (pairCoords ℂ (embed p)) = Complex.ofReal (f p)
    rw [pairCoords_embed]
    exact heq (pairCoords ℝ p) (pairCoords_mem_ball hr hp')

end TwistBand
