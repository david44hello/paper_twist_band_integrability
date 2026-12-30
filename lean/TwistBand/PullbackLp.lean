-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Maximal
public import TwistBand.SobolevTransport

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem pullback_lipschitz {W : ℝ → ℝ} (hb : BoundedSlopes W) :
    ∃ K : NNReal, LipschitzWith K W := by
  obtain ⟨m, M, hm, hM, h⟩ := hb
  have hd : ∀ x y : ℝ, x ≤ y → dist (W x) (W y) ≤ M * dist x y := by
    intro x y hxy
    obtain ⟨hlo, hhi⟩ := h x y hxy
    have hw : 0 ≤ W y - W x :=
      (mul_nonneg hm.le (sub_nonneg.mpr hxy)).trans hlo
    rw [dist_comm (W x) (W y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hhi
  refine ⟨⟨M, hM.le⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hd x y hxy
  · rw [dist_comm (W x) (W y), dist_comm x y]
    exact hd y x hyx

private theorem pullback_image_Ioc {W : ℝ → ℝ}
    (hw : StrictMono W) (hc : Continuous W)
    {a b : ℝ} (hab : a < b) :
    W '' Ioc a b = Ioc (W a) (W b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hw hx.1, hw.monotone hx.2⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ :=
      intermediate_value_Icc hab.le hc.continuousOn
        (show y ∈ Icc (W a) (W b) from ⟨hy.1.le, hy.2⟩)
    exact ⟨x, ⟨hw.lt_iff_lt.mp hy.1, hx.2⟩, rfl⟩

private theorem pullback_locallyFinite (μ : Measure ℝ)
    (hμ : ∀ a b : ℝ, a < b → μ (Ioc a b) < ⊤) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  refine ⟨Ioc (x - 1) (x + 1), ?_, hμ _ _ (by linarith)⟩
  exact Ioc_mem_nhds (by linarith) (by linarith)

private theorem pullback_image_bound {W : ℝ → ℝ} (hb : BoundedSlopes W) :
    ∃ c : ENNReal, (∀ s : Set ℝ, volume (W '' s) ≤ c * volume s) ∧ c < ⊤ := by
  obtain ⟨K, hK⟩ := pullback_lipschitz hb
  have hc : Continuous W := hK.continuous
  obtain ⟨m, M, hm, hM, h⟩ := hb
  have hw : StrictMono W := by
    intro a b hab
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr hab)).trans_le (h a b hab.le).1)
  have hemb : MeasurableEmbedding W := by
    first
    | exact hc.measurable.measurableEmbedding hw.injective
    | exact hc.measurableEmbedding hw.injective
    | exact MeasurableEmbedding.of_continuous_injective hc hw.injective
    | exact MeasurableEmbedding.of_measurable_injective hc.measurable hw.injective
  have hcomap (s : Set ℝ) :
      (volume : Measure ℝ).comap W s = volume (W '' s) := by
    first
    | rw [hemb.comap_apply]
    | apply Measure.comap_apply
      all_goals
        first
        | exact hw.injective
        | exact hemb.measurableSet_image'
        | exact fun _ hs => hemb.measurableSet_image' _ hs
  have hg : Monotone (fun x : ℝ => M * x - W x) := by
    intro a b hab
    dsimp
    linarith [(h a b hab).2]
  have hgc : Continuous (fun x : ℝ => M * x - W x) :=
    (continuous_const.mul continuous_id).sub hc
  let G : StieltjesFunction ℝ :=
    ⟨fun x => M * x - W x, hg, fun _ => hgc.continuousWithinAt⟩
  let c := ENNReal.ofReal M
  have hI (a b : ℝ) (hab : a < b) :
      (c • (volume : Measure ℝ)) (Ioc a b) =
        ((volume : Measure ℝ).comap W + G.measure) (Ioc a b) := by
    simp only [Measure.smul_apply, Measure.add_apply, hcomap,
      pullback_image_Ioc hw hc hab, Real.volume_Ioc, G.measure_Ioc]
    change ENNReal.ofReal M * ENNReal.ofReal (b - a) =
      ENNReal.ofReal (W b - W a) +
        ENNReal.ofReal (M * b - W b - (M * a - W a))
    have h₁ : 0 ≤ W b - W a :=
      sub_nonneg.mpr (hw.monotone hab.le)
    have h₂ : 0 ≤ M * b - W b - (M * a - W a) :=
      sub_nonneg.mpr (hg hab.le)
    rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_add h₁ h₂]
    congr 1
    ring
  have hfinite (a b : ℝ) (hab : a < b) :
      (c • (volume : Measure ℝ)) (Ioc a b) < ⊤ := by
    rw [Measure.smul_apply, Real.volume_Ioc]
    change ENNReal.ofReal M * ENNReal.ofReal (b - a) < ⊤
    finiteness
  letI : IsLocallyFiniteMeasure (c • (volume : Measure ℝ)) :=
    pullback_locallyFinite _ hfinite
  have heq : c • (volume : Measure ℝ) =
      (volume : Measure ℝ).comap W + G.measure := by
    refine Measure.ext_of_Ioc (c • (volume : Measure ℝ))
      ((volume : Measure ℝ).comap W + G.measure) ?_
    intro a b hab
    exact hI a b hab
  refine ⟨c, ?_, ENNReal.ofReal_lt_top⟩
  intro s
  have hs := congrArg (fun μ : Measure ℝ => μ s) heq
  change (c • (volume : Measure ℝ)) s =
    ((volume : Measure ℝ).comap W + G.measure) s at hs
  rw [Measure.smul_apply, Measure.add_apply, hcomap] at hs
  change c * volume s = volume (W '' s) + G.measure s at hs
  rw [hs]
  exact le_add_of_nonneg_right bot_le

private theorem pullback_preimage_bound (e : ℝ ≃ₜ ℝ) (he : StrictMono e)
    {c : ENNReal}
    (hc : ∀ s : Set ℝ, volume (e.symm '' s) ≤ c * volume s)
    (s : Set ℝ) :
    volume.restrict (Icc (0 : ℝ) period) (e ⁻¹' s) ≤
      c * volume.restrict (Icc (e 0) (e period)) s := by
  rw [Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_apply' measurableSet_Icc]
  refine le_trans (measure_mono ?_) (hc (s ∩ Icc (e 0) (e period)))
  rintro x ⟨hx, hxi⟩
  exact ⟨e x, ⟨hx, he.monotone hxi.1, he.monotone hxi.2⟩,
    e.symm_apply_apply x⟩

private theorem pullback_map_bound (e : ℝ ≃ₜ ℝ) (he : StrictMono e)
    {c : ENNReal}
    (hc : ∀ s : Set ℝ, volume (e.symm '' s) ≤ c * volume s) :
    Measure.map e (volume.restrict (Icc (0 : ℝ) period)) ≤
      c • volume.restrict (Icc (e 0) (e period)) := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs, Measure.smul_apply]
  exact pullback_preimage_bound e he hc s

theorem periodic_pullback {V : ℝ → ℝ} (hv : Lift V) (hb : BoundedSlopes V)
    (hs : PositiveSpeed V) (M : ℝ → ℝ) (P : ℝ → Prop)
    (hM : MemLp M 2 (volume.restrict (Icc (V 0) (V period))))
    (hP : ∀ᵐ x ∂(volume.restrict (Icc (V 0) (V period))), P x) :
    MemLp (M ∘ V) 2 (volume.restrict (Icc 0 period)) ∧
    ∀ᵐ y ∂(volume.restrict (Icc 0 period)), P (V y) := by
  obtain ⟨e, rfl, he, hi, _⟩ := slope_lift_homeomorph hb hv
  obtain ⟨c, hc, hfin⟩ := pullback_image_bound hi
  have hmap := pullback_map_bound e he hc
  constructor
  · have hMc : MemLp M 2 (c • volume.restrict (Icc (e 0) (e period))) := by
      apply hM.smul_measure
      exact hfin.ne
    have hMp := hMc.mono_measure hmap
    exact hMp.comp_of_map e.continuous.measurable.aemeasurable
  · rw [ae_iff] at hP ⊢
    have hle := pullback_preimage_bound e he hc {x | ¬ P x}
    rw [hP, mul_zero] at hle
    exact le_antisymm hle bot_le

end TwistBand
