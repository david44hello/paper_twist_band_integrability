-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Maximal
public import TwistBand.SobolevTransport

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open AbsolutelyContinuousOnInterval

private theorem ps_period_pos : 0 < period := by
  unfold period
  positivity

private theorem ps_period_neg {g : ℝ → ℝ} {t : ℝ}
    (hp : Function.Periodic g t) : Function.Periodic g (-t) := by
  intro x
  simpa only [add_assoc, neg_add_cancel, add_zero] using (hp (x + -t)).symm

private theorem ps_hasDeriv_shift {g : ℝ → ℝ} {t x : ℝ}
    (hp : Function.Periodic g t)
    (hd : DifferentiableAt ℝ g (x + t)) :
    HasDerivAt g (deriv g (x + t)) x := by
  have he : (fun y => g (y + t)) = g := funext hp
  have hh : HasDerivAt (fun y => g (y + t)) (deriv g (x + t) * 1) x :=
    hd.hasDerivAt.comp x ((hasDerivAt_id' x).add_const t)
  rw [he, mul_one] at hh
  exact hh

private theorem ps_deriv_shift {g : ℝ → ℝ} {t : ℝ}
    (hp : Function.Periodic g t) (x : ℝ) :
    deriv g (x + t) = deriv g x := by
  by_cases hd : DifferentiableAt ℝ g (x + t)
  · exact (ps_hasDeriv_shift hp hd).deriv.symm
  · have hx : ¬ DifferentiableAt ℝ g x := by
      intro h
      apply hd
      have h' : DifferentiableAt ℝ g (x + t + -t) := by
        simpa only [add_assoc, add_neg_cancel, add_zero] using h
      exact (ps_hasDeriv_shift (ps_period_neg hp) h').differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd,
      deriv_zero_of_not_differentiableAt hx]

private theorem ps_disjoint {u : ℝ → ℝ} (hu : Monotone u)
    {x y z w : ℝ} (h : Disjoint (uIoc x y) (uIoc z w)) :
    Disjoint (uIoc (u x) (u y)) (uIoc (u z) (u w)) := by
  change Disjoint (Ioc (min (u x) (u y)) (max (u x) (u y)))
    (Ioc (min (u z) (u w)) (max (u z) (u w)))
  rw [← hu.map_min, ← hu.map_max, ← hu.map_min, ← hu.map_max]
  have hreflect : ∀ p q : ℝ, u p < u q → p < q := by
    intro p q hpq
    exact lt_of_not_ge (fun hqp => hpq.not_ge (hu hqp))
  apply Set.disjoint_left.mpr
  rintro v ⟨hx, hy⟩ ⟨hz, hw⟩
  have hxy : min (max x y) (max z w) ∈ uIoc x y :=
    ⟨lt_min (hreflect _ _ (hx.trans_le hy))
      (hreflect _ _ (hx.trans_le hw)), min_le_left _ _⟩
  have hzw : min (max x y) (max z w) ∈ uIoc z w :=
    ⟨lt_min (hreflect _ _ (hz.trans_le hy))
      (hreflect _ _ (hz.trans_le hw)), min_le_right _ _⟩
  exact Set.disjoint_left.mp h hxy hzw

private def ps_map (u : ℝ → ℝ) (E : ℕ × (ℕ → ℝ × ℝ)) :
    ℕ × (ℕ → ℝ × ℝ) :=
  (E.1, fun i => (u (E.2 i).1, u (E.2 i).2))

private def ps_var (f : ℝ → ℝ) (E : ℕ × (ℕ → ℝ × ℝ)) : ℝ :=
  ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)

private theorem ps_var_nonneg (f : ℝ → ℝ) (E : ℕ × (ℕ → ℝ × ℝ)) :
    0 ≤ ps_var f E := by
  unfold ps_var
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

private theorem ps_map_length {u : ℝ → ℝ}
    (hlip : ∀ x y, dist (u x) (u y) ≤ dist x y) :
    Tendsto (ps_map u) totalLengthFilter totalLengthFilter := by
  have h : Tendsto (ps_var id) totalLengthFilter (𝓝 0) := by
    exact tendsto_comap
  change Tendsto (ps_map u) totalLengthFilter (comap (ps_var id) (𝓝 0))
  apply tendsto_comap_iff.mpr
  refine squeeze_zero (fun E => ps_var_nonneg id (ps_map u E)) ?_ h
  intro E
  change (∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2)) ≤
    ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2
  exact Finset.sum_le_sum fun i _ => hlip _ _

private theorem ps_map_disj {u : ℝ → ℝ} {a b c d : ℝ}
    (hu : Monotone u) (hm : MapsTo u (uIcc a b) (uIcc c d)) :
    MapsTo (ps_map u) (disjWithin a b) (disjWithin c d) := by
  rintro ⟨n, s⟩ h
  have h₁ (i : ℕ) : (s i).1 ∈ uIcc a b → u (s i).1 ∈ uIcc c d :=
    fun hi => hm hi
  have h₂ (i : ℕ) : (s i).2 ∈ uIcc a b → u (s i).2 ∈ uIcc c d :=
    fun hi => hm hi
  have hd (i j : ℕ) :
      Disjoint (uIoc (s i).1 (s i).2) (uIoc (s j).1 (s j).2) →
      Disjoint (uIoc (u (s i).1) (u (s i).2))
        (uIoc (u (s j).1) (u (s j).2)) :=
    ps_disjoint hu
  simp only [disjWithin, ps_map, mem_setOf_eq, Set.PairwiseDisjoint,
    Set.Pairwise, Function.onFun] at h ⊢
  grind

private theorem ps_ac_map {f u : ℝ → ℝ} {a b c d : ℝ}
    (hf : AbsolutelyContinuousOnInterval f c d)
    (hu : Monotone u)
    (hlip : ∀ x y, dist (u x) (u y) ≤ dist x y)
    (hm : MapsTo u (uIcc a b) (uIcc c d)) :
    AbsolutelyContinuousOnInterval (f ∘ u) a b := by
  have hlen := ps_map_length hlip
  have hdisj : Tendsto (ps_map u) (principal (disjWithin a b))
      (principal (disjWithin c d)) := by
    apply tendsto_principal.mpr
    apply eventually_principal.mpr
    exact ps_map_disj hu hm
  have hmap : Tendsto (ps_map u)
      (totalLengthFilter ⊓ principal (disjWithin a b))
      (totalLengthFilter ⊓ principal (disjWithin c d)) :=
    tendsto_inf.mpr
      ⟨hlen.mono_left inf_le_left, hdisj.mono_left inf_le_right⟩
  change Tendsto (ps_var f)
    (totalLengthFilter ⊓ principal (disjWithin c d)) (𝓝 0) at hf
  exact hf.comp hmap

private theorem ps_clip_dist (m x y : ℝ) :
    dist (min x m) (min y m) ≤ dist x y ∧
      dist (max x m) (max y m) ≤ dist x y := by
  have h₁ := le_abs_self (x - y)
  have h₂ := neg_le_abs (x - y)
  simp only [Real.dist_eq, min_def, max_def]
  split_ifs <;> constructor <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem ps_clip_triangle (g : ℝ → ℝ) (m x y : ℝ) :
    dist (g x) (g y) ≤
      dist (g (min x m)) (g (min y m)) +
      dist (g (max x m)) (g (max y m)) := by
  rcases le_total x m with hx | hx <;> rcases le_total y m with hy | hy
  · simp [min_eq_left hx, min_eq_left hy, max_eq_right hx, max_eq_right hy]
  · simpa only [min_eq_left hx, min_eq_right hy, max_eq_right hx,
      max_eq_left hy] using dist_triangle (g x) (g m) (g y)
  · simpa only [min_eq_right hx, min_eq_left hy, max_eq_left hx,
      max_eq_right hy, add_comm] using dist_triangle (g x) (g m) (g y)
  · simp [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy]

private theorem ps_ac_join {g : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hl : AbsolutelyContinuousOnInterval g a m)
    (hr : AbsolutelyContinuousOnInterval g m b) :
    AbsolutelyContinuousOnInterval g a b := by
  have hl' := ps_ac_map (a := a) (b := b) (u := fun x => min x m) hl
    (fun _ _ h => min_le_min h le_rfl)
    (fun x y => (ps_clip_dist m x y).1) (by
      rw [uIcc_of_le (ham.trans hmb), uIcc_of_le ham]
      intro x hx
      exact ⟨le_min hx.1 ham, min_le_right _ _⟩)
  have hr' := ps_ac_map (a := a) (b := b) (u := fun x => max x m) hr
    (fun _ _ h => max_le_max h le_rfl)
    (fun x y => (ps_clip_dist m x y).2) (by
      rw [uIcc_of_le (ham.trans hmb), uIcc_of_le hmb]
      intro x hx
      exact ⟨le_max_right _ _, max_le hx.2 hmb⟩)
  change Tendsto (ps_var (g ∘ fun x => min x m))
    (totalLengthFilter ⊓ principal (disjWithin a b)) (𝓝 0) at hl'
  change Tendsto (ps_var (g ∘ fun x => max x m))
    (totalLengthFilter ⊓ principal (disjWithin a b)) (𝓝 0) at hr'
  have hadd := hl'.add hr'
  rw [zero_add] at hadd
  change Tendsto (ps_var g)
    (totalLengthFilter ⊓ principal (disjWithin a b)) (𝓝 0)
  refine squeeze_zero (ps_var_nonneg g) ?_ hadd
  intro E
  change ps_var g E ≤ ps_var (g ∘ fun x => min x m) E +
    ps_var (g ∘ fun x => max x m) E
  unfold ps_var
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => ps_clip_triangle g m _ _

private def ps_good (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval g a b ∧
    IntervalIntegrable (fun x => (deriv g x) ^ 2) volume a b

private theorem ps_good_shift {g : ℝ → ℝ} {a b t : ℝ}
    (hp : Function.Periodic g t) (hab : a ≤ b)
    (hg : ps_good g a b) :
    ps_good g (a - t) (b - t) := by
  have hu : Monotone (fun x : ℝ => x + t) := by
    intro x y h
    dsimp
    linarith
  have hm : MapsTo (fun x : ℝ => x + t)
      (uIcc (a - t) (b - t)) (uIcc a b) := by
    rw [uIcc_of_le (by linarith : a - t ≤ b - t), uIcc_of_le hab]
    intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    change a ≤ x + t ∧ x + t ≤ b
    constructor <;> linarith
  have h₁ := ps_ac_map hg.1 hu (by
    intro x y
    simp only [Real.dist_eq, add_sub_add_right_eq_sub]
    exact le_rfl) hm
  have he : (g ∘ fun x => x + t) = g := funext hp
  rw [he] at h₁
  refine ⟨h₁, ?_⟩
  have h₂ := hg.2.comp_add_right t
  simpa only [ps_deriv_shift hp] using h₂

private theorem ps_good_join {g : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hl : ps_good g a m) (hr : ps_good g m b) :
    ps_good g a b := by
  exact ⟨ps_ac_join ham hmb hl.1 hr.1, hl.2.trans hr.2⟩

private theorem ps_good_multiples {g : ℝ → ℝ}
    (hp : Function.Periodic g period)
    (h₀ : ps_good g 0 period) (n : ℕ) :
    ps_good g 0 (((n : ℝ) + 1) * period) ∧
      Function.Periodic g (((n : ℝ) + 1) * period) := by
  have hP := ps_period_pos
  induction n with
  | zero =>
      simpa using And.intro h₀ hp
  | succ n ih =>
      let t : ℝ := ((n : ℝ) + 1) * period
      have ht : 0 ≤ t := by
        dsimp [t]
        positivity
      have hstep : (((n + 1 : ℕ) : ℝ) + 1) * period = t + period := by
        dsimp [t]
        push_cast
        ring
      rw [hstep]
      have hp' : Function.Periodic g t := ih.2
      have hright : ps_good g t (t + period) := by
        have hs := ps_good_shift (ps_period_neg hp') hP.le h₀
        simpa only [sub_neg_eq_add, zero_add, add_comm period t] using hs
      refine ⟨ps_good_join ht (by linarith) ih.1 hright, ?_⟩
      intro x
      rw [← add_assoc, hp (x + t), hp' x]

private theorem ps_good_symmetric {g : ℝ → ℝ}
    (hp : Function.Periodic g period)
    (h₀ : ps_good g 0 period) (n : ℕ) :
    ps_good g (-(((n : ℝ) + 1) * period)) (((n : ℝ) + 1) * period) := by
  have hP := ps_period_pos
  have ht : 0 ≤ ((n : ℝ) + 1) * period := by positivity
  obtain ⟨hr, hp'⟩ := ps_good_multiples hp h₀ n
  have hl := ps_good_shift hp' ht hr
  rw [zero_sub, sub_self] at hl
  exact ps_good_join (neg_nonpos.mpr ht) ht hl hr

theorem sobolev_on_all_intervals {g : ℝ → ℝ} (hp : Function.Periodic g period)
    (ha : AbsolutelyContinuousOnInterval g 0 period)
    (hl : MemLp (deriv g) 2 (volume.restrict (Icc 0 period))) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b ∧
    MemLp (deriv g) 2 (volume.restrict (uIcc a b)) := by
  have hP := ps_period_pos
  have h₀ : ps_good g 0 period := by
    refine ⟨ha, ?_⟩
    have hi : IntegrableOn (fun x => (deriv g x) ^ 2) (Icc 0 period) volume :=
      hl.integrable_sq
    rw [intervalIntegrable_iff, uIoc_of_le hP.le]
    exact hi.mono_set Ioc_subset_Icc_self
  obtain ⟨n, hn⟩ := exists_nat_gt ((|a| + |b|) / period)
  let t : ℝ := ((n : ℝ) + 1) * period
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  have hbound : |a| + |b| ≤ t := by
    have hn' := (div_lt_iff₀ hP).mp hn
    dsimp [t]
    linarith
  have ha' : |a| ≤ t := by linarith [abs_nonneg b]
  have hb' : |b| ≤ t := by linarith [abs_nonneg a]
  have hsub : uIcc a b ⊆ Icc (-t) t := by
    change Icc (min a b) (max a b) ⊆ Icc (-t) t
    exact Icc_subset_Icc
      (le_min (abs_le.mp ha').1 (abs_le.mp hb').1)
      (max_le (abs_le.mp ha').2 (abs_le.mp hb').2)
  have hsym : ps_good g (-t) t := ps_good_symmetric hp h₀ n
  have horder : -t ≤ t := by linarith
  constructor
  · have hm : MapsTo (id : ℝ → ℝ) (uIcc a b) (uIcc (-t) t) := by
      rw [uIcc_of_le horder]
      exact fun _ hx => hsub hx
    exact ps_ac_map hsym.1 monotone_id (fun _ _ => le_rfl) hm
  · have hi : IntegrableOn (fun x => (deriv g x) ^ 2) (Icc (-t) t) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      have hi' := hsym.2
      rwa [intervalIntegrable_iff, uIoc_of_le horder] at hi'
    exact (memLp_two_iff_integrable_sq
      (measurable_deriv g).aestronglyMeasurable).mpr (hi.mono_set hsub)

end TwistBand
