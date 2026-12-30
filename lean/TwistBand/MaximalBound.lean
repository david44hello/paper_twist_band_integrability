-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Maximal
public import TwistBand.SobolevTransport

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private theorem maximal_periodic_bound {g : ℝ → ℝ}
    (hg : Continuous g) (hp : Function.Periodic g period) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, |g x| ≤ L := by
  have hper : 0 < period := by
    unfold period
    positivity
  obtain ⟨L, hL⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) period)).exists_bound_of_continuousOn
      hg.continuousOn
  refine ⟨L, (norm_nonneg _).trans (hL 0 ⟨le_rfl, hper.le⟩), ?_⟩
  intro x
  let k : ℤ := ⌊x / period⌋
  have hlo : (k : ℝ) * period ≤ x :=
    (le_div_iff₀ hper).mp (Int.floor_le (x / period))
  have hhi : x < ((k : ℝ) + 1) * period :=
    (div_lt_iff₀ hper).mp (Int.lt_floor_add_one (x / period))
  have hm : x - (k : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor <;> linarith
  have he := (hp.zsmul k) (x - (k : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at he
  rw [he, ← Real.norm_eq_abs]
  exact hL _ hm

private theorem maximal_interval_subset {a b x z : ℝ}
    (hx : x ∈ Icc a b) (hz : |z - x| ≤ 1) :
    uIcc x z ⊆ Icc (a - 1) (b + 1) := by
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have hl : a - 1 ≤ min x z :=
    le_min (by linarith [hx.1]) (by linarith [hx.1])
  have hr : max x z ≤ b + 1 :=
    max_le (by linarith [hx.2]) (by linarith [hx.2])
  intro t ht
  change min x z ≤ t ∧ t ≤ max x z at ht
  exact ⟨hl.trans ht.1, ht.2.trans hr⟩

private theorem maximal_cutoff_integral {g : ℝ → ℝ} {a b x z : ℝ}
    (hg : AbsolutelyContinuousOnInterval g x z)
    (hx : x ∈ Icc a b) (hz : |z - x| ≤ 1) :
    (∫ t in x..z, (Icc (a - 1) (b + 1)).indicator (deriv g) t) =
      g z - g x := by
  rw [← hg.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr
  intro t ht
  exact Set.indicator_of_mem (maximal_interval_subset hx hz ht) _

private theorem maximal_ae_differentiable {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) (hab : a ≤ b) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ g x := by
  have hv : BoundedVariationOn g (uIcc a b) := hg.boundedVariationOn
  rw [ae_restrict_iff' measurableSet_Icc]
  simpa only [uIcc_of_le hab] using hv.ae_differentiableAt_of_mem_uIcc

private theorem maximal_pointwise {f : ℝ → ℝ} {a b x A L : ℝ}
    (hs : ∀ u v : ℝ, AbsolutelyContinuousOnInterval (deriv f) u v)
    (hL : 0 ≤ L) (hb : ∀ t : ℝ, |deriv f t| ≤ L)
    (hx : x ∈ Icc a b) (hA : 0 ≤ A)
    (havg : ∀ z : ℝ,
      |∫ t in x..z, (Icc (a - 1) (b + 1)).indicator (deriv (deriv f)) t| ≤
        A * |z - x|) :
    majorant f x (A + 2 * L) := by
  have h2L : 0 ≤ 2 * L := by positivity
  have hnonneg : 0 ≤ A + 2 * L := add_nonneg hA h2L
  refine ⟨hnonneg, ?_⟩
  intro z
  by_cases hz : |z - x| ≤ 1
  · have hi := havg z
    rw [maximal_cutoff_integral (hs x z) hx hz] at hi
    exact hi.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2L) (abs_nonneg _))
  · have hz' : 1 ≤ |z - x| := (lt_of_not_ge hz).le
    calc
      |deriv f z - deriv f x| ≤ |deriv f z| + |deriv f x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (deriv f z) (deriv f x)
      _ ≤ 2 * L := by linarith [hb z, hb x]
      _ ≤ A + 2 * L := le_add_of_nonneg_left hA
      _ ≤ (A + 2 * L) * |z - x| :=
        le_mul_of_one_le_right hnonneg hz'

theorem derivative_majorant {f : ℝ → ℝ} (hmax : AverageControl)
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic (deriv f) period)
    (hs : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (deriv f) a b ∧
      MemLp (deriv (deriv f)) 2 (volume.restrict (uIcc a b)))
    (a b : ℝ) (hab : a ≤ b) :
    ∃ M : ℝ → ℝ, MemLp M 2 (volume.restrict (Icc a b)) ∧
      ∀ᵐ x ∂(volume.restrict (Icc a b)),
        majorant f x (M x) ∧ DifferentiableAt ℝ (deriv f) x := by
  obtain ⟨L, hL, hbound⟩ :=
    maximal_periodic_bound (hf.continuous_deriv le_rfl) hp
  let g : ℝ → ℝ := (Icc (a - 1) (b + 1)).indicator (deriv (deriv f))
  have hab' : a - 1 ≤ b + 1 := by linarith
  have hg : MemLp g 2 (volume : Measure ℝ) := by
    have hmeas : NullMeasurableSet (Icc (a - 1) (b + 1))
        (volume : Measure ℝ) :=
      measurableSet_Icc.nullMeasurableSet
    dsimp only [g]
    rw [memLp_indicator_iff_restrict hmeas]
    simpa only [uIcc_of_le hab'] using (hs (a - 1) (b + 1)).2
  obtain ⟨A, hA, havg⟩ := hmax g hg
  letI : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact isCompact_Icc.measure_lt_top⟩
  have hAr : MemLp A 2 (volume.restrict (Icc a b)) :=
    hA.mono_measure Measure.restrict_le_self
  have hconst : MemLp (fun _ : ℝ => 2 * L) 2
      (volume.restrict (Icc a b)) :=
    memLp_const _
  refine ⟨fun x => A x + 2 * L, hAr.add hconst, ?_⟩
  have hd := maximal_ae_differentiable (hs a b).1 hab
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae havg, hd] with x hx hax hdx
  exact ⟨maximal_pointwise (fun u v => (hs u v).1)
    hL hbound hx hax.1 hax.2, hdx⟩

end TwistBand
