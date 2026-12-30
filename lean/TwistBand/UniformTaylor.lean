-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Taylor
public import TwistBand.Frame

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private lemma compact_buffer {U K : Set Plane} (ho : IsOpen U)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ (r : ℝ) (L : Set Plane), 0 < r ∧ IsCompact L ∧ L ⊆ U ∧
      ∀ p ∈ K, ∀ w : Plane, ‖w‖ ≤ r → p + w ∈ L := by
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_thickening_subset_open ho hs
  let S : Set (Plane × Plane) := K ×ˢ Metric.closedBall (0 : Plane) (δ / 2)
  let a : Plane × Plane → Plane := fun z => z.1 + z.2
  have hS : IsCompact S := hk.prod (isCompact_closedBall _ _)
  have ha : Continuous a := continuous_fst.add continuous_snd
  refine ⟨δ / 2, a '' S, half_pos hδ, hS.image ha, ?_, ?_⟩
  · rintro _ ⟨⟨p, w⟩, hz, rfl⟩
    change p ∈ K ∧ w ∈ Metric.closedBall (0 : Plane) (δ / 2) at hz
    have hw : ‖w‖ ≤ δ / 2 := by
      simpa [Metric.mem_closedBall] using hz.2
    have hd : dist (p + w) p < δ := by
      simpa [dist_eq_norm] using hw.trans_lt (half_lt_self hδ)
    change p + w ∈ U
    exact hsub (Metric.mem_thickening_iff.mpr ⟨p, hz.1, hd⟩)
  · intro p hp w hw
    refine ⟨(p, w), ?_, rfl⟩
    change p ∈ K ∧ w ∈ Metric.closedBall (0 : Plane) (δ / 2)
    exact ⟨hp, by simpa [Metric.mem_closedBall] using hw⟩

private lemma interval_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t - f 0‖ ≤ C := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hb h0 ht
  calc
    ‖f t - f 0‖ ≤ C * t := by
      simpa only [norm_sub_rev (f 0) (f t), sub_zero, zero_sub, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg ht.1] using h
    _ ≤ C := mul_le_of_le_one_right hC ht.2

private lemma along_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (p w : Plane) (t : ℝ)
    (hf : DifferentiableAt ℝ f (p + t • w)) :
    HasDerivAt (fun s : ℝ => f (p + s • w))
      (fderiv ℝ f (p + t • w) w) t := by
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w t := by
    have h := (hasDerivAt_const t p).add ((hasDerivAt_id' t).smul_const w)
    simp only [one_smul, zero_add] at h
    exact h
  exact hf.hasFDerivAt.comp_hasDerivAt t hl

private lemma compact_pair_bound {E G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup G]
    (f : Plane → E) (g : Plane → G) {L : Set Plane} (hl : IsCompact L)
    (hc : ∀ z ∈ L, ContinuousAt f z ∧ ContinuousAt g z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ L, ‖f z‖ ≤ C ∧ ‖g z‖ ≤ C := by
  let b : Plane → ℝ := fun z => ‖f z‖ + ‖g z‖
  have hb : ContinuousOn b L := by
    intro z hz
    obtain ⟨hf, hg⟩ := hc z hz
    exact (hf.norm.add hg.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := (hl.image_of_continuousOn hb).bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hz
  have hm : b z ≤ M := hM (mem_image_of_mem b hz)
  have h : ‖f z‖ + ‖g z‖ ≤ max M 1 := hm.trans (le_max_left _ _)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

set_option maxHeartbeats 1600000 in
private lemma compact_variation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Plane → E} {L : Set Plane}
    (ha : AnalyticOnNhd ℝ G L) (hl : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ L, ‖(2 : ℝ)⁻¹ • G z‖ ≤ C) ∧
      ∀ p w : Plane, (∀ s ∈ Icc (0 : ℝ) 1, p + s • w ∈ L) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖G (p + t • w) - G p‖ ≤ C * ‖w‖ := by
  have hc : ∀ z ∈ L,
      ContinuousAt (fun y => (2 : ℝ)⁻¹ • G y) z ∧
      ContinuousAt (fderiv ℝ G) z := by
    intro z hz
    have hs : ContinuousAt (fun _ : Plane => (2 : ℝ)⁻¹) z :=
      continuousAt_const
    exact ⟨hs.smul (ha z hz).continuousAt, (ha z hz).fderiv.continuousAt⟩
  obtain ⟨C, hC, hb⟩ := compact_pair_bound
    (fun y => (2 : ℝ)⁻¹ • G y) (fderiv ℝ G) hl hc
  refine ⟨C, hC, fun z hz => (hb z hz).1, ?_⟩
  intro p w hseg t ht
  have he : ‖G (p + t • w) - G (p + (0 : ℝ) • w)‖ ≤ C * ‖w‖ := by
    refine interval_bound
      (f := fun s : ℝ => G (p + s • w))
      (f' := fun s => fderiv ℝ G (p + s • w) w)
      (mul_nonneg hC.le (norm_nonneg w)) ?_ ?_ ht
    · intro s hs
      exact along_segment G p w s (ha _ (hseg s hs)).differentiableAt
    · intro s hs
      exact ((fderiv ℝ G (p + s • w)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hb _ (hseg s hs)).2 (norm_nonneg w))
  simpa only [zero_smul, add_zero] using he

set_option maxHeartbeats 2400000 in
private lemma segment_taylor_of_variation {F : Plane → Plane} {p w : Plane} {C : ℝ}
    (hC : 0 ≤ C)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ F (p + t • w))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ F) (p + t • w) -
        fderiv ℝ (fderiv ℝ F) p‖ ≤ C * ‖w‖) :
    ‖F (p + w) - F p - fderiv ℝ F p w - hessian F p w w‖ ≤ C * ‖w‖ ^ 3 := by
  let x : ℝ → Plane := fun t => p + t • w
  let A : ℝ → Plane →L[ℝ] Plane := fun t => fderiv ℝ F (x t)
  let B : ℝ → Plane →L[ℝ] Plane →L[ℝ] Plane :=
    fun t => fderiv ℝ (fderiv ℝ F) (x t)
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖B t - B 0‖ ≤ C * ‖w‖ := by
    intro t ht
    simpa only [B, x, zero_smul, add_zero] using hb t ht
  have hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖A t - A 0 - t • B 0 w‖ ≤ C * ‖w‖ * ‖w‖ := by
    let R : ℝ → Plane →L[ℝ] Plane := fun s => A s - A 0 - s • B 0 w
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt R ((B s - B 0) w) s := by
      intro s hs
      have h : HasDerivAt A (B s w) s :=
        along_segment (fderiv ℝ F) p w s (ha s hs).fderiv.differentiableAt
      have hR := (h.sub_const (A 0)).sub
        ((hasDerivAt_id' s).smul_const (B 0 w))
      simp only [one_smul] at hR
      exact hR
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(B s - B 0) w‖ ≤ C * ‖w‖ * ‖w‖ := by
      intro s hs
      exact ((B s - B 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hB s hs) hw)
    intro t ht
    have he := interval_bound (f := R) (f' := fun s => (B s - B 0) w)
      (mul_nonneg (mul_nonneg hC hw) hw) hd hbound ht
    simp only [R, sub_self, zero_smul, sub_zero] at he
    exact he
  let R : ℝ → Plane := fun s =>
    F (x s) - F (x 0) - s • A 0 w - (s * s * (2 : ℝ)⁻¹) • B 0 w w
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt R ((A s - A 0 - s • B 0 w) w) s := by
    intro s hs
    have h : HasDerivAt (fun t => F (x t)) (A s w) s :=
      along_segment F p w s (ha s hs).differentiableAt
    have hq : HasDerivAt (fun t : ℝ => t * t * (2 : ℝ)⁻¹) s s := by
      have he := ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).mul_const ((2 : ℝ)⁻¹)
      simp only [one_mul, mul_one, show (s + s) * (2 : ℝ)⁻¹ = s by ring] at he
      exact he
    have hR := ((h.sub_const (F (x 0))).sub
      ((hasDerivAt_id' s).smul_const (A 0 w))).sub
        (hq.smul_const (B 0 w w))
    simp only [one_smul] at hR
    exact hR
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(A s - A 0 - s • B 0 w) w‖ ≤ C * ‖w‖ * ‖w‖ * ‖w‖ := by
    intro s hs
    exact ((A s - A 0 - s • B 0 w).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hA s hs) hw)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have he := interval_bound (f := R) (f' := fun s => (A s - A 0 - s • B 0 w) w)
    (mul_nonneg (mul_nonneg (mul_nonneg hC hw) hw) hw) hd hbound h1
  rw [show C * ‖w‖ ^ 3 = C * ‖w‖ * ‖w‖ * ‖w‖ by ring]
  simp only [R, A, B, x, zero_smul, add_zero, one_smul, one_mul,
    zero_mul, sub_self, sub_zero] at he
  exact he

set_option maxHeartbeats 2400000 in
theorem compact_taylor {F : Plane → Plane} {U K : Set Plane} (ho : IsOpen U)
    (ha : AnalyticOnNhd ℝ F U) (hk : IsCompact K) (hs : K ⊆ U) :
    uniformTaylor F U K := by
  obtain ⟨r, L, hr, hl, hlu, hball⟩ := compact_buffer ho hk hs
  have hal : AnalyticOnNhd ℝ F L := fun z hz => ha z (hlu hz)
  have h₂ : AnalyticOnNhd ℝ (fderiv ℝ (fderiv ℝ F)) L := by
    intro z hz
    exact (hal z hz).fderiv.fderiv
  obtain ⟨C, hC, hb, hv⟩ := compact_variation h₂ hl
  refine ⟨C, r, hC, hr, ?_⟩
  intro p hp
  have hpL : p ∈ L := by
    simpa using hball p hp 0 (by simpa using hr.le)
  refine ⟨hb p hpL, ?_⟩
  intro w hw
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • w ∈ L := by
    intro t ht
    apply hball p hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
  refine ⟨hlu (hball p hp w hw), segment_taylor_of_variation hC.le ?_ ?_⟩
  · intro t ht
    exact hal _ (hseg t ht)
  · exact hv p w hseg

end TwistBand
