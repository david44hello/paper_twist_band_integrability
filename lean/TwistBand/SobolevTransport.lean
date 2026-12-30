-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Energy
open AbsolutelyContinuousOnInterval

private theorem transport_period_pos : 0 < period := by
  unfold period
  positivity

private theorem transport_shift {g : ℝ → ℝ} (hp : Function.Periodic g period)
    (v : ℝ) :
    ∃ c : ℝ, Function.Periodic g c ∧ 0 ≤ v + c ∧ v + c ≤ period := by
  have ht := transport_period_pos
  let k : ℤ := Int.floor (v / period)
  have hlo : (k : ℝ) * period ≤ v :=
    (le_div_iff₀ ht).mp (Int.floor_le (v / period))
  have hhi : v < ((k : ℝ) + 1) * period :=
    (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (v / period))
  refine ⟨(-k : ℤ) • period, hp.zsmul (-k), ?_, ?_⟩
  · rw [zsmul_eq_mul, Int.cast_neg]
    linarith
  · rw [zsmul_eq_mul, Int.cast_neg]
    linarith

private theorem transport_shift_sub {g : ℝ → ℝ} {c : ℝ}
    (hp : Function.Periodic g period) (hc : Function.Periodic g c) :
    Function.Periodic g (c - period) := by
  intro x
  calc
    g (x + (c - period)) = g (x + (c - period) + period) := (hp _).symm
    _ = g (x + c) := by congr 1; ring
    _ = g x := hc x

private theorem transport_inverse_bounds {W : ℝ → ℝ}
    (hb : BoundedSlopes W) (c : ℝ) :
    StrictMono (fun x => W (x - c)) ∧
      ∃ K : NNReal, LipschitzWith K (fun x => W (x - c)) := by
  obtain ⟨m, M, hm, hM, hs⟩ := hb
  let u : ℝ → ℝ := fun x => W (x - c)
  have hb' (x y : ℝ) (hxy : x ≤ y) :
      m * (y - x) ≤ u y - u x ∧ u y - u x ≤ M * (y - x) := by
    have h := hs (x - c) (y - c) (by linarith)
    rw [show y - c - (x - c) = y - x by ring] at h
    exact h
  have hu : StrictMono u := by
    intro x y hxy
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr hxy)).trans_le (hb' x y hxy.le).1)
  have hd (x y : ℝ) (hxy : x ≤ y) :
      dist (u y) (u x) ≤ M * dist y x := by
    rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hu.monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (hb' x y hxy).2
  refine ⟨hu, ⟨M, hM.le⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (u x) (u y) ≤ M * dist x y
  rcases le_total y x with h | h
  · exact hd y x h
  · rw [dist_comm (u x) (u y), dist_comm x y]
    exact hd x y h

private theorem transport_disjoint {u : ℝ → ℝ} (hu : Monotone u)
    {x y z w : ℝ} (h : Disjoint (uIoc x y) (uIoc z w)) :
    Disjoint (uIoc (u x) (u y)) (uIoc (u z) (u w)) := by
  have hI (s t : ℝ) :
      uIoc (u s) (u t) = Ioc (u (min s t)) (u (max s t)) := by
    change Ioc (min (u s) (u t)) (max (u s) (u t)) = _
    rcases le_total s t with hst | hst
    · rw [min_eq_left hst, max_eq_right hst,
        min_eq_left (hu hst), max_eq_right (hu hst)]
    · rw [min_eq_right hst, max_eq_left hst,
        min_eq_right (hu hst), max_eq_left (hu hst)]
  have hlt {s t : ℝ} (hst : u s < u t) : s < t := by
    exact lt_of_not_ge (fun hts => (not_lt_of_ge (hu hts)) hst)
  rw [hI x y, hI z w, Set.disjoint_left]
  intro t ht ht'
  have hx : min (max x y) (max z w) ∈ uIoc x y := by
    change min x y < min (max x y) (max z w) ∧
      min (max x y) (max z w) ≤ max x y
    exact ⟨lt_min (hlt (ht.1.trans_le ht.2))
      (hlt (ht.1.trans_le ht'.2)), min_le_left _ _⟩
  have hz : min (max x y) (max z w) ∈ uIoc z w := by
    change min z w < min (max x y) (max z w) ∧
      min (max x y) (max z w) ≤ max z w
    exact ⟨lt_min (hlt (ht'.1.trans_le ht.2))
      (hlt (ht'.1.trans_le ht'.2)), min_le_right _ _⟩
  exact Set.disjoint_left.mp h hx hz

private def transport_map (u : ℝ → ℝ) (E : ℕ × (ℕ → ℝ × ℝ)) :
    ℕ × (ℕ → ℝ × ℝ) :=
  (E.1, fun i => (u (E.2 i).1, u (E.2 i).2))

private theorem transport_map_length {u : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hlip : ∀ x y, dist (u x) (u y) ≤ K * dist x y) :
    Tendsto (transport_map u) totalLengthFilter totalLengthFilter := by
  apply (hasBasis_totalLengthFilter.tendsto_iff
    hasBasis_totalLengthFilter).mpr
  intro ε hε
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro E hE
  change (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε / K at hE
  change (∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2)) < ε
  calc
    (∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2))
        ≤ ∑ i ∈ Finset.range E.1, K * dist (E.2 i).1 (E.2 i).2 :=
      Finset.sum_le_sum (fun i _ => hlip _ _)
    _ = K * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
      rw [Finset.mul_sum]
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hK).mp hE

private theorem transport_map_disj {u : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hu : Monotone u)
    (hm : MapsTo u (Icc a b) (Icc c d)) :
    MapsTo (transport_map u) (disjWithin a b) (disjWithin c d) := by
  have hm' : MapsTo u (uIcc a b) (uIcc c d) := by
    rwa [uIcc_of_le hab, uIcc_of_le hcd]
  intro E hE
  constructor
  · intro i hi
    exact ⟨hm' (hE.1 i hi).1, hm' (hE.1 i hi).2⟩
  · intro i hi j hj hij
    exact transport_disjoint hu (hE.2 hi hj hij)

private theorem transport_ac_mono {f u : ℝ → ℝ} {a b c d K : ℝ}
    (hf : AbsolutelyContinuousOnInterval f c d)
    (hab : a ≤ b) (hcd : c ≤ d) (hu : Monotone u)
    (hK : 0 < K)
    (hlip : ∀ x y, dist (u x) (u y) ≤ K * dist x y)
    (hm : MapsTo u (Icc a b) (Icc c d)) :
    AbsolutelyContinuousOnInterval (f ∘ u) a b := by
  have hlen := transport_map_length hK hlip
  have hd : Tendsto (transport_map u)
      (Filter.principal (disjWithin a b))
      (Filter.principal (disjWithin c d)) :=
    tendsto_principal_principal.mpr (transport_map_disj hab hcd hu hm)
  have ht : Tendsto (transport_map u)
      (totalLengthFilter ⊓ Filter.principal (disjWithin a b))
      (totalLengthFilter ⊓ Filter.principal (disjWithin c d)) :=
    tendsto_inf.mpr ⟨hlen.mono_left inf_le_left, hd.mono_left inf_le_right⟩
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  exact hf.comp ht

private theorem transport_ac_comp {f u : ℝ → ℝ} {a b : ℝ} {K : NNReal}
    (hf : AbsolutelyContinuousOnInterval f 0 period)
    (hab : a ≤ b) (hu : StrictMono u) (hlip : LipschitzWith K u)
    (hm : MapsTo u (Icc a b) (Icc 0 period)) :
    AbsolutelyContinuousOnInterval (f ∘ u) a b := by
  refine transport_ac_mono (K := (K : ℝ) + 1) hf hab
    transport_period_pos.le hu.monotone (by positivity) ?_ hm
  intro x y
  exact (hlip.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

private theorem transport_clip_dist (x y a : ℝ) :
    dist (min x a) (min y a) ≤ dist x y ∧
      dist (max x a) (max y a) ≤ dist x y := by
  have h₁ := le_abs_self (x - y)
  have h₂ := neg_le_abs (x - y)
  have h₃ := abs_nonneg (x - y)
  simp only [Real.dist_eq, abs_le]
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, max_eq_right hx, max_eq_right hy]
    constructor <;> constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy]
    constructor <;> constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy]
    constructor <;> constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy]
    constructor <;> constructor <;> linarith

private theorem transport_ac_join {g : ℝ → ℝ} {a : ℝ}
    (hg : Continuous g) (ha : 0 ≤ a) (hb : a ≤ period)
    (hl : AbsolutelyContinuousOnInterval g 0 a)
    (hr : AbsolutelyContinuousOnInterval g a period) :
    AbsolutelyContinuousOnInterval g 0 period := by
  have hleft : AbsolutelyContinuousOnInterval
      (g ∘ fun x => min x a) 0 period := by
    refine transport_ac_mono (u := fun x => min x a) (K := 1)
      hl transport_period_pos.le ha ?_ zero_lt_one ?_ ?_
    · intro x y hxy
      exact le_min ((min_le_left x a).trans hxy) (min_le_right x a)
    · intro x y
      rw [one_mul]
      exact (transport_clip_dist x y a).1
    · intro x hx
      exact ⟨le_min hx.1 ha, min_le_right _ _⟩
  have hright : AbsolutelyContinuousOnInterval
      (g ∘ fun x => max x a) 0 period := by
    refine transport_ac_mono (u := fun x => max x a) (K := 1)
      hr transport_period_pos.le hb ?_ zero_lt_one ?_ ?_
    · intro x y hxy
      exact max_le (hxy.trans (le_max_left y a)) (le_max_right y a)
    · intro x y
      rw [one_mul]
      exact (transport_clip_dist x y a).2
    · intro x hx
      exact ⟨le_max_right _ _, max_le hx.2 hb⟩
  have hconst : AbsolutelyContinuousOnInterval
      (g ∘ fun _ : ℝ => a) 0 period := by
    refine transport_ac_mono (u := fun _ : ℝ => a) (K := 1)
      hl transport_period_pos.le ha ?_ zero_lt_one ?_ ?_
    · intro x y hxy
      exact le_rfl
    · intro x y
      simp [dist_nonneg]
    · intro x hx
      exact ⟨ha, le_rfl⟩
  have heq : g = (g ∘ fun x => min x a) + (g ∘ fun x => max x a) -
      (g ∘ fun _ : ℝ => a) := by
    funext x
    change g x = g (min x a) + g (max x a) - g a
    rcases le_total x a with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
      ring
    · rw [min_eq_right hx, max_eq_left hx]
      ring
  rw [heq]
  exact (hleft.add hright).sub hconst

private theorem transport_sq_bound {m d u w : ℝ}
    (hm : 0 < m) (hmd : m ≤ d) (h : w = u * d ∨ u = 0) :
    ‖|d| • (u ^ 2)‖ ≤ m⁻¹ * w ^ 2 := by
  have hd : 0 < d := hm.trans_le hmd
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos hd,
    abs_of_nonneg (mul_nonneg hd.le (sq_nonneg u)),
    ← div_eq_inv_mul, le_div_iff₀ hm]
  rcases h with hw | hu
  · rw [hw]
    calc
      d * u ^ 2 * m ≤ d * u ^ 2 * d :=
        mul_le_mul_of_nonneg_left hmd (mul_nonneg hd.le (sq_nonneg u))
      _ = (u * d) ^ 2 := by ring
  · rw [hu]
    simpa using sq_nonneg w

private theorem transport_integrable_image {W D f : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0 : ℝ) period, HasDerivWithinAt W (D x) (Icc 0 period) x)
    (hi : InjOn W (Icc 0 period))
    (hint : IntegrableOn (fun x => |D x| • f (W x)) (Icc 0 period)) :
    IntegrableOn f (W '' (Icc 0 period)) := by
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Icc hd hi f).mpr hint

private theorem transport_integrable_shift {g V : ℝ → ℝ} {c : ℝ}
    (hV : StrictMono V) (hs : PositiveSpeed V) (hc : Function.Periodic g c)
    (hl : MemLp (deriv (g ∘ V)) 2 (volume.restrict (Icc 0 period))) :
    IntegrableOn (fun x => (deriv g x) ^ 2)
      ((fun y => V y + c) '' (Icc 0 period)) := by
  let W : ℝ → ℝ := fun y => V y + c
  have hw : Continuous W := hs.1.continuous.add continuous_const
  have hmono : StrictMono W := by
    intro x y hxy
    change V x + c < V y + c
    linarith [hV hxy]
  have hd (y : ℝ) : HasDerivAt W (deriv V y) y :=
    ((hs.1.differentiable (by simp)) y).hasDerivAt.add_const c
  have heq : g ∘ W = g ∘ V := by
    funext y
    exact hc (V y)
  have hne : (Icc (0 : ℝ) period).Nonempty :=
    ⟨0, le_rfl, transport_period_pos.le⟩
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (hs.1.continuous_deriv (by simp)).continuousOn
  have hi : MeasureTheory.Integrable (fun y : ℝ => (deriv (g ∘ V) y) ^ 2)
      (volume.restrict (Icc 0 period)) :=
    (memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp hl
  have hm : Measurable (fun y => deriv g (W y)) :=
    (measurable_deriv g).comp hw.measurable
  have hmeas : Measurable (fun y => |deriv V y| • (deriv g (W y)) ^ 2) := by
    simp only [smul_eq_mul, pow_two]
    exact (measurable_deriv V).abs.mul (hm.mul hm)
  change IntegrableOn (fun x => (deriv g x) ^ 2) (W '' (Icc 0 period))
  refine transport_integrable_image (D := deriv V)
    (fun y _ => (hd y).hasDerivWithinAt) hmono.injective.injOn ?_
  refine (hi.const_mul (deriv V z)⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  change ‖|deriv V y| • (deriv g (W y)) ^ 2‖ ≤
    (deriv V z)⁻¹ * (deriv (g ∘ V) y) ^ 2
  apply transport_sq_bound (hs.2 z) (hmin hy)
  by_cases hg' : DifferentiableAt ℝ g (W y)
  · left
    have hchain : HasDerivAt (g ∘ W) (deriv g (W y) * deriv V y) y :=
      hg'.hasDerivAt.comp y (hd y)
    rw [heq] at hchain
    exact hchain.deriv
  · exact Or.inr (deriv_zero_of_not_differentiableAt hg')

private theorem transport_piece {g : ℝ → ℝ} (e : ℝ ≃ₜ ℝ)
    (he : StrictMono e) (hi : BoundedSlopes e.symm)
    (hs : PositiveSpeed e)
    (ha : AbsolutelyContinuousOnInterval (g ∘ e) 0 period)
    (hl : MemLp (deriv (g ∘ e)) 2 (volume.restrict (Icc 0 period)))
    {c a b : ℝ} (hc : Function.Periodic g c) (hab : a ≤ b)
    (hlo : e 0 + c ≤ a) (hhi : b ≤ e period + c) :
    AbsolutelyContinuousOnInterval g a b ∧
      IntegrableOn (fun x => (deriv g x) ^ 2) (Icc a b) := by
  let u : ℝ → ℝ := fun x => e.symm (x - c)
  obtain ⟨hu, K, hlip⟩ := transport_inverse_bounds hi c
  have hm : MapsTo u (Icc a b) (Icc 0 period) := by
    intro x hx
    constructor
    · apply he.le_iff_le.mp
      change e 0 ≤ e (e.symm (x - c))
      rw [e.apply_symm_apply]
      linarith [hx.1]
    · apply he.le_iff_le.mp
      change e (e.symm (x - c)) ≤ e period
      rw [e.apply_symm_apply]
      linarith [hx.2]
  have hfun : (g ∘ e) ∘ u = g := by
    funext x
    change g (e (e.symm (x - c))) = g x
    rw [e.apply_symm_apply]
    simpa only [sub_add_cancel] using (hc (x - c)).symm
  constructor
  · rw [← hfun]
    exact transport_ac_comp ha hab hu hlip hm
  · apply (transport_integrable_shift he hs hc hl).mono_set
    intro x hx
    refine ⟨u x, hm hx, ?_⟩
    change e (e.symm (x - c)) + c = x
    rw [e.apply_symm_apply, sub_add_cancel]

theorem transfer_w12 {g V : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g period)
    (hv : Lift V) (hb : BoundedSlopes V) (hs : PositiveSpeed V)
    (ha : AbsolutelyContinuousOnInterval (g ∘ V) 0 period)
    (hl : MemLp (deriv (g ∘ V)) 2 (volume.restrict (Icc 0 period))) :
    AbsolutelyContinuousOnInterval g 0 period ∧
    MemLp (deriv g) 2 (volume.restrict (Icc 0 period)) := by
  obtain ⟨e, he, hmono, hinv, _⟩ := slope_lift_homeomorph hb hv
  subst V
  obtain ⟨c, hc, ha0, hap⟩ := transport_shift hp (e 0)
  have hend : e period = e 0 + period := by
    simpa only [zero_add] using hv 0
  have hleft := transport_piece e hmono hinv hs ha hl
    (transport_shift_sub hp hc) ha0 (by linarith) (by linarith)
  have hright := transport_piece e hmono hinv hs ha hl
    hc hap le_rfl (by linarith)
  constructor
  · exact transport_ac_join hg ha0 hap hleft.1 hright.1
  · apply (memLp_two_iff_integrable_sq
      (measurable_deriv g).aestronglyMeasurable).mpr
    apply (hleft.2.union hright.2).mono_set
    intro x hx
    rcases le_total x (e 0 + c) with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩

end TwistBand
