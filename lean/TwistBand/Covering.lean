-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.Covering

open scoped ENNReal


/-- Hausdorff–Cantelli for a countable family whose members still cover
`E` after deleting any finite collection of indices. -/
theorem hausdorffMeasure_zero_of_cofinite_cover
    {X ι : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Countable ι] {E : Set X} (V : ι → Set X)
    {σ : ℝ} (hσ : 0 < σ)
    (hcover : ∀ s : Finset ι, E ⊆ ⋃ i : {i : ι // i ∉ s}, V i.1)
    (hsum : (∑' i, Metric.ediam (V i) ^ σ) ≠ ⊤) :
    Measure.hausdorffMeasure σ E = 0 := by
  classical
  let cost (s : Finset ι) : ℝ≥0∞ :=
    ∑' i : {i : ι // i ∉ s}, Metric.ediam (V i.1) ^ σ
  have hcost : Tendsto cost atTop (𝓝 0) :=
    ENNReal.tendsto_tsum_compl_atTop_zero hsum
  -- Each remaining diameter is at most the inverse power of the tail cost.
  have hr : Tendsto (fun s => cost s ^ σ⁻¹) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (inv_pos.mpr hσ)] using
      hcost.ennrpow_const (σ⁻¹)
  have hdiam : ∀ s : Finset ι, ∀ i : {i : ι // i ∉ s},
      Metric.ediam (V i.1) ≤ cost s ^ σ⁻¹ := by
    intro s i
    apply (ENNReal.le_rpow_inv_iff hσ).mpr
    exact le_tsum
      (fun k : {k : ι // k ∉ s} => Metric.ediam (V k.1) ^ σ) i
  -- Apply Mathlib's [Hausdorff covering bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Hausdorff.html#MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum).
  refine le_antisymm ?_ bot_le
  calc
    Measure.hausdorffMeasure σ E ≤ liminf cost atTop := by
      exact Measure.hausdorffMeasure_le_liminf_tsum
        (ι := fun s : Finset ι => {i : ι // i ∉ s})
        σ E (fun s => cost s ^ σ⁻¹) hr (fun _ i => V i.1)
        (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
    _ = 0 := hcost.liminf_eq

/-- The order and digit vector of a cylinder satisfying the exponential cutoff. -/
abbrev CylinderIndex (q : (j : ℕ) → (Fin j → ℕ) → ℕ) (A : ℝ) :=
  Σ j : ℕ, {d : Fin j → ℕ // Real.exp (A * (j : ℝ)) < (q j d : ℝ)}

variable {E : Set ℝ}
variable {q : (j : ℕ) → (Fin j → ℕ) → ℕ}
variable {U : (j : ℕ) → (Fin j → ℕ) → Set ℝ}

/-- The fixed-exponent covering argument of §6. Boundedness and the
diameter estimate suffice, so the cylinders may be arbitrary bounded sets. -/
theorem hausdorffMeasure_zero_of_cylinders
    (hq : ∀ j d, 0 < q j d)
    (hbdd : ∀ j d, Bornology.IsBounded (U j d))
    (hdiam : ∀ j d, Metric.diam (U j d) ≤ ((q j d : ℝ) ^ 2)⁻¹)
    {A σ : ℝ} (hσ : 0 < σ)
    (hcover : ∀ x ∈ E, ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      ∃ d : Fin j → ℕ,
        Real.exp (A * (j : ℝ)) < (q j d : ℝ) ∧ x ∈ U j d)
    (hsum : Summable (fun i : CylinderIndex q A =>
      (((q i.1 i.2.1 : ℝ) ^ 2)⁻¹) ^ σ)) :
    Measure.hausdorffMeasure σ E = 0 := by
  classical
  refine hausdorffMeasure_zero_of_cofinite_cover
    (E := E) (fun i : CylinderIndex q A => U i.1 i.2.1) hσ ?_ ?_
  · -- Choose an order strictly larger than every deleted order.
    intro s x hx
    obtain ⟨j, hj, d, hd, hxU⟩ :=
      hcover x hx (s.sup (fun i => i.1) + 1)
    let i : CylinderIndex q A := ⟨j, ⟨d, hd⟩⟩
    have hi : i ∉ s := by
      intro his
      have hle : j ≤ s.sup (fun k => k.1) :=
        Finset.le_sup (f := fun k : CylinderIndex q A => k.1) his
      exact Nat.not_succ_le_self _ (hj.trans hle)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxU⟩
  · -- Compare extended diameters with the summable real bounds.
    refine ne_of_lt (lt_of_le_of_lt ?_ hsum.tsum_ofReal_lt_top)
    refine tsum_le_tsum ?_
    rintro ⟨j, ⟨d, _⟩⟩
    have hq' : 0 < (q j d : ℝ) := Nat.cast_pos.mpr (hq j d)
    have hed : Metric.ediam (U j d) ≤
        ENNReal.ofReal (((q j d : ℝ) ^ 2)⁻¹) := by
      apply Metric.ediam_le_of_forall_dist_le
      intro x hx y hy
      exact (Metric.dist_le_diam_of_mem (hbdd j d) hx hy).trans
        (hdiam j d)
    exact (ENNReal.rpow_le_rpow hed hσ.le).trans_eq
      (ENNReal.ofReal_rpow_of_pos (p := σ)
        (inv_pos.mpr (pow_pos hq' 2)))

/-- The Hausdorff dimension bound of §6. The cutoff may depend on the
exponent. The covering hypothesis supplies arbitrarily large orders for
every positive cutoff. -/
theorem dimH_le_half_of_cylinders
    (hq : ∀ j d, 0 < q j d)
    (hbdd : ∀ j d, Bornology.IsBounded (U j d))
    (hdiam : ∀ j d, Metric.diam (U j d) ≤ ((q j d : ℝ) ^ 2)⁻¹)
    (hcover : ∀ A : ℝ, 0 < A → ∀ x ∈ E, ∀ N : ℕ,
      ∃ j : ℕ, N ≤ j ∧ ∃ d : Fin j → ℕ,
        Real.exp (A * (j : ℝ)) < (q j d : ℝ) ∧ x ∈ U j d)
    (hsum : ∀ σ : ℝ, 1 / 2 < σ → ∃ A : ℝ, 0 < A ∧
      Summable (fun i : CylinderIndex q A =>
        (((q i.1 i.2.1 : ℝ) ^ 2)⁻¹) ^ σ)) :
    dimH E ≤ (1 / 2 : ℝ≥0∞) := by
  -- Mathlib's [dimension criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/MetricSpace/HausdorffDimension.html#dimH_le).
  refine dimH_le ?_
  intro σ htop
  rcases le_or_gt (σ : ℝ) (1 / 2 : ℝ) with hσ | hσ
  · have hle := ENNReal.ofReal_le_ofReal hσ
    rw [ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hle
    exact hle
  · obtain ⟨A, hA, hsumA⟩ := hsum (σ : ℝ) hσ
    have hpos : 0 < (σ : ℝ) :=
      lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hσ
    have hzero : Measure.hausdorffMeasure (σ : ℝ) E = 0 :=
      hausdorffMeasure_zero_of_cylinders
        (q := q) (U := U) (E := E) (A := A)
        hq hbdd hdiam hpos (hcover A hA) hsumA
    exact (ENNReal.zero_ne_top (hzero.symm.trans htop)).elim

end TwistBand.Covering
