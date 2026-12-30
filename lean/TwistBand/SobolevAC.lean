-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Energy

private theorem quotient_continuous {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    Continuous (quotient g t) := by
  have hshift : Continuous (fun x : ℝ => g (x + t)) :=
    hg.comp (continuous_id.add continuous_const)
  exact (hshift.sub hg).div_const t

private theorem quotient_integral_tendsto {g : ℝ → ℝ} (hg : Continuous g)
    (a b : ℝ) :
    Tendsto (fun t : ℝ => ∫ x in a..b, quotient g t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (g b - g a)) := by
  let F : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..y, g x
  have hF (y : ℝ) : HasDerivAt F (g y) y := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _)
      ⟨Set.univ, Filter.univ_mem, hg.aestronglyMeasurable⟩
      hg.continuousAt
  have hlim (y : ℝ) :
      Tendsto (fun t : ℝ => (F (y + t) - F y) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (g y)) := by
    have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (hF y)).mono_left hfilter
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using ht
  have hsub (u v : ℝ) : (∫ x in u..v, g x) = F v - F u := by
    have hadd : F u + (∫ x in u..v, g x) = F v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    linarith only [hadd]
  refine ((hlim b).sub (hlim a)).congr' ?_
  filter_upwards with t
  have hshift : Continuous (fun x : ℝ => g (x + t)) :=
    hg.comp (continuous_id.add continuous_const)
  change (F (b + t) - F b) / t - (F (a + t) - F a) / t =
    ∫ x in a..b, (g (x + t) - g x) / t
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_sub (hshift.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right,
    hsub (a + t) (b + t), hsub a b]
  ring

private theorem young_abs_le (x : ℝ) {r : ℝ} (hr : 0 < r) :
    |x| ≤ r * x ^ 2 + 1 / r := by
  have hs := sq_nonneg (r * |x| - 1)
  rw [sub_sq, mul_pow, sq_abs] at hs
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hr]
  nlinarith only [hs, mul_nonneg hr.le (abs_nonneg x)]

private theorem integral_young_of_le {f : ℝ → ℝ} (hf : Continuous f)
    {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) :
    |∫ x in a..b, f x| ≤
      r * (∫ x in uIoc a b, (f x) ^ 2) + dist a b / r := by
  have hq : Continuous (fun x : ℝ => r * (f x) ^ 2) :=
    continuous_const.mul (hf.pow 2)
  have hc : Continuous (fun _ : ℝ => 1 / r) := continuous_const
  calc
    |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := f) (μ := volume) hab)
    _ ≤ ∫ x in a..b, r * (f x) ^ 2 + 1 / r := by
      exact intervalIntegral.integral_mono_on hab
        (hf.abs.intervalIntegrable _ _) ((hq.add hc).intervalIntegrable _ _)
        (fun x _ => young_abs_le (f x) hr)
    _ = r * (∫ x in uIoc a b, (f x) ^ 2) + dist a b / r := by
      rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, uIoc_of_le hab,
        ← intervalIntegral.integral_of_le hab, Real.dist_eq,
        abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      ring

private theorem integral_young {f : ℝ → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    |∫ x in a..b, f x| ≤
      r * (∫ x in uIoc a b, (f x) ^ 2) + dist a b / r := by
  rcases le_total a b with hab | hba
  · exact integral_young_of_le hf hr hab
  · rw [intervalIntegral.integral_symm, abs_neg, uIoc_comm, dist_comm]
    exact integral_young_of_le hf hr hba

private theorem interval_inside_period {a b : ℝ}
    (ha : a ∈ uIcc 0 period) (hb : b ∈ uIcc 0 period) :
    uIoc a b ⊆ Ioc 0 period := by
  have hp : 0 ≤ period := by
    unfold period
    positivity
  rw [uIcc_of_le hp] at ha hb
  exact Ioc_subset_Ioc (le_min ha.1 hb.1) (max_le ha.2 hb.2)

private theorem sum_square_integral_le {ι : Type} (s : Finset ι)
    (u v : ι → ℝ)
    (hsub : ∀ i ∈ s, uIoc (u i) (v i) ⊆ Ioc 0 period)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => uIoc (u i) (v i)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ i ∈ s, ∫ x in uIoc (u i) (v i), (f x) ^ 2) ≤
      ∫ x in (0 : ℝ)..period, (f x) ^ 2 := by
  have hp : 0 ≤ period := by
    unfold period
    positivity
  have hfull : IntegrableOn (fun x => (f x) ^ 2) (Ioc 0 period) volume :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : ∀ i ∈ s, MeasurableSet (uIoc (u i) (v i)) :=
    fun _ _ => measurableSet_Ioc
  have hi : ∀ i ∈ s,
      IntegrableOn (fun x => (f x) ^ 2) (uIoc (u i) (v i)) volume :=
    fun i his => hfull.mono_set (hsub i his)
  have hu : (⋃ i ∈ s, uIoc (u i) (v i)) ⊆ Ioc 0 period := by
    exact iUnion₂_subset hsub
  have heq :
      (∫ x in ⋃ i ∈ s, uIoc (u i) (v i), (f x) ^ 2) =
        ∑ i ∈ s, ∫ x in uIoc (u i) (v i), (f x) ^ 2 := by
    apply integral_biUnion_finset <;> assumption
  rw [← heq, intervalIntegral.integral_of_le hp]
  exact setIntegral_mono_set hfull
    (Eventually.of_forall (fun x => sq_nonneg (f x)))
    (Eventually.of_forall (fun _ hx => hu hx))

private theorem sum_integral_young {ι : Type} (s : Finset ι)
    (u v : ι → ℝ)
    (hsub : ∀ i ∈ s, uIoc (u i) (v i) ⊆ Ioc 0 period)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => uIoc (u i) (v i)))
    {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ s, |∫ x in (u i)..(v i), f x|) ≤
      r * (∫ x in (0 : ℝ)..period, (f x) ^ 2) +
        (∑ i ∈ s, dist (u i) (v i)) / r := by
  calc
    (∑ i ∈ s, |∫ x in (u i)..(v i), f x|) ≤
        ∑ i ∈ s, (r * (∫ x in uIoc (u i) (v i), (f x) ^ 2) +
          dist (u i) (v i) / r) :=
      Finset.sum_le_sum (fun i _ => integral_young hf hr (u i) (v i))
    _ = r * (∑ i ∈ s, ∫ x in uIoc (u i) (v i), (f x) ^ 2) +
        (∑ i ∈ s, dist (u i) (v i)) / r := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    _ ≤ r * (∫ x in (0 : ℝ)..period, (f x) ^ 2) +
        (∑ i ∈ s, dist (u i) (v i)) / r :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (sum_square_integral_le s u v hsub hd hf) hr.le) le_rfl

private theorem partition_bound {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ}
    (hC : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x in (0 : ℝ)..period, (quotient g t x) ^ 2) ≤ C)
    {r : ℝ} (hr : 0 < r)
    {ι : Type} (s : Finset ι) (u v : ι → ℝ)
    (hsub : ∀ i ∈ s, uIoc (u i) (v i) ⊆ Ioc 0 period)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => uIoc (u i) (v i))) :
    (∑ i ∈ s, dist (g (u i)) (g (v i))) ≤
      r * C + (∑ i ∈ s, dist (u i) (v i)) / r := by
  have hlim :
      Tendsto
        (fun t : ℝ => ∑ i ∈ s, |∫ x in (u i)..(v i), quotient g t x|)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ i ∈ s, dist (g (u i)) (g (v i)))) := by
    refine tendsto_finsetSum _ ?_
    intro i _
    rw [Real.dist_eq, abs_sub_comm]
    exact (quotient_integral_tendsto hg (u i) (v i)).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [hC] with t ht
  exact (sum_integral_young s u v hsub hd (quotient_continuous hg t) hr).trans
    (add_le_add (mul_le_mul_of_nonneg_left ht hr.le) le_rfl)

private theorem ac_of_small_sums {g : ℝ → ℝ}
    (hs : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ι : Type) (s : Finset ι) (u v : ι → ℝ),
        (∀ i ∈ s, uIoc (u i) (v i) ⊆ Ioc 0 period) →
        (s : Set ι).PairwiseDisjoint (fun i => uIoc (u i) (v i)) →
        (∑ i ∈ s, dist (u i) (v i)) ≤ δ →
        (∑ i ∈ s, dist (g (u i)) (g (v i))) < ε) :
    AbsolutelyContinuousOnInterval g 0 period := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hs ε hε
  clear hs
  refine ⟨δ, hδ, ?_⟩
  intros
  try
    rename_i hpart hlen
    rcases hpart with ⟨h₁, h₂⟩
  first
  | apply hsmall
  | apply le_of_lt
    apply hsmall
  · clear hsmall
    intro i hi
    try
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe,
        Finset.mem_range, Set.mem_Iio] at *
    try have hi₁ := @h₁ i hi
    try have hi₂ := @h₂ i hi
    first
    | assumption
    | exact interval_inside_period hi₁.1 hi₁.2
    | exact interval_inside_period hi₂.1 hi₂.2
    | exact interval_inside_period hi₁ hi₂
    | exact interval_inside_period (hi₁ left_mem_uIcc) (hi₁ right_mem_uIcc)
    | exact interval_inside_period (hi₂ left_mem_uIcc) (hi₂ right_mem_uIcc)
    | have hp : 0 ≤ period := by
        unfold period
        positivity
      rw [← uIoc_of_le hp]
      assumption
    | apply interval_inside_period <;> grind
  · clear hsmall
    first
    | assumption
    | simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.PairwiseDisjoint,
        Set.Pairwise, Finset.mem_coe, Finset.mem_range, Set.mem_Iio] at *
      first
      | assumption
      | intro i hi j hj hij
        first
        | exact @h₁ i hi j hj hij
        | exact @h₂ i hi j hj hij
        | grind
  · first
    | assumption
    | exact le_of_lt (by assumption)
    | grind

theorem quotient_ac {g : ℝ → ℝ} (hg : Continuous g) (h : bounded g) :
    AbsolutelyContinuousOnInterval g 0 period := by
  obtain ⟨C, hC, henergy⟩ := h
  apply ac_of_small_sums
  intro ε hε
  let r : ℝ := ε / (2 * C)
  have hr : 0 < r := by
    unfold r
    positivity
  have hrC : r * C = ε / 2 := by
    unfold r
    field_simp
  refine ⟨ε / 4 * r, by positivity, ?_⟩
  intro ι s u v hsub hd hlen
  have hlen' : (∑ i ∈ s, dist (u i) (v i)) / r ≤ ε / 4 :=
    (div_le_iff₀ hr).mpr hlen
  refine lt_of_le_of_lt (partition_bound hg henergy hr s u v hsub hd) ?_
  rw [hrC]
  linarith only [hlen', hε]

end TwistBand
