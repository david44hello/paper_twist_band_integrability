-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Region

theorem patch_volume (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    {x y : ℝ} (hxy : x ≤ y) :
    MeasurableSet (patch u v x y) ∧
    volume (patch u v x y) = ENNReal.ofReal (area (width u v) x y) := by
  have hu' : Continuous (fun z : Plane => u z.1) := hu.comp continuous_fst
  have hv' : Continuous (fun z : Plane => v z.1) := hv.comp continuous_fst
  have hbase : MeasurableSet ((Prod.fst : Plane → ℝ) ⁻¹' Icc x y) :=
    measurableSet_Icc.preimage measurable_fst
  have hm : MeasurableSet (patch u v x y) := by
    exact hbase.inter
      ((isClosed_le (hu'.min hv') continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd (hu'.max hv')).measurableSet)
  refine ⟨hm, ?_⟩
  have hw : Continuous (width u v) := (hv.sub hu).abs
  have hi : MeasureTheory.Integrable (width u v) (volume.restrict (Icc x y)) :=
    hw.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc x y)] width u v :=
    Filter.Eventually.of_forall fun t => abs_nonneg (v t - u t)
  have hslice (t : ℝ) :
      volume (Prod.mk t ⁻¹' patch u v x y) =
        (Icc x y).indicator (fun s => ENNReal.ofReal (width u v s)) t := by
    by_cases ht : t ∈ Icc x y
    · have hs : Prod.mk t ⁻¹' patch u v x y = uIcc (u t) (v t) := by
        ext p
        change (t ∈ Icc x y ∧ p ∈ uIcc (u t) (v t)) ↔ p ∈ uIcc (u t) (v t)
        exact and_iff_right ht
      rw [hs, Set.indicator_of_mem ht]
      change volume (Icc (min (u t) (v t)) (max (u t) (v t))) =
        ENNReal.ofReal |v t - u t|
      rw [Real.volume_Icc]
      rcases le_total (u t) (v t) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_left h, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr h)]
    · have hs : Prod.mk t ⁻¹' patch u v x y = ∅ := by
        ext p
        change (t ∈ Icc x y ∧ p ∈ uIcc (u t) (v t)) ↔ False
        exact ⟨fun hp => ht hp.1, False.elim⟩
      simp only [hs, measure_empty, Set.indicator, if_neg ht]
  change (volume : Measure ℝ).prod (volume : Measure ℝ) (patch u v x y) =
    ENNReal.ofReal (area (width u v) x y)
  rw [Measure.prod_apply hm, area, intervalIntegral.integral_of_le hxy,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hi hn,
    ← lintegral_indicator measurableSet_Icc]
  exact lintegral_congr hslice

end TwistBand
