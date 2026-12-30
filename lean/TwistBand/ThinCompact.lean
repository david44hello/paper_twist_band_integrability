-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma thin_period_pos : 0 < period := by
  unfold period
  exact mul_pos (by norm_num) Real.pi_pos

private lemma thin_reduce_base (x : ℝ) :
    ∃ y ∈ Icc (0 : ℝ) period, ∀ f : ℝ → ℝ,
      Function.Periodic f period → f y = f x := by
  have hp := thin_period_pos
  let n : ℤ := ⌊x / period⌋
  have hle : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hlt : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  refine ⟨x - (n : ℝ) * period, ⟨sub_nonneg.mpr hle, by linarith⟩, ?_⟩
  intro f hf
  have he := hf.zsmul n (x - (n : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at he
  exact he.symm

private lemma thin_vertical_dist (x p q : ℝ) :
    dist (x, p) (x, q) = |p - q| := by
  rw [Prod.dist_eq]
  change max (dist x x) (dist p q) = |p - q|
  rw [dist_self, max_eq_right (dist_nonneg : 0 ≤ dist p q), Real.dist_eq]

private lemma thin_local_vertical {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (hb : LocalBiLip D γ) (c : ℝ) (hc : c ∈ D) (x : ℝ) :
    ∃ r m M : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧
      ∀ y d : ℝ, d ∈ D → dist y x < r → |d - c| < r →
        m * |d - c| ≤ |γ d y - γ c y| ∧
        |γ d y - γ c y| ≤ M * |d - c| := by
  obtain ⟨r, m, M, hr, hm, hM, h⟩ := hb (x, c) hc
  refine ⟨r / 2, m, M, by linarith, hm, hM, ?_⟩
  intro y d hd hy hdc
  have hball (e : ℝ) (he : |e - c| < r / 2) :
      (y, e) ∈ Metric.ball (x, c) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist y x) (dist e c) < r
    refine max_lt_iff.mpr ⟨by linarith, ?_⟩
    rw [Real.dist_eq]
    linarith
  have hcc : |c - c| < r / 2 := by
    rw [sub_self, abs_zero]
    linarith
  have h' := h (y, d) ⟨hball d hdc, hd⟩ (y, c) ⟨hball c hcc, hc⟩
  simpa only [leafMap, thin_vertical_dist] using h'

private lemma thin_compact_vertical {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (hb : LocalBiLip D γ) (c : ℝ) (hc : c ∈ D) :
    ∃ R m M : ℝ, 0 < R ∧ 0 < m ∧ 0 < M ∧
      ∀ d : ℝ, d ∈ D → |d - c| < R →
        ∀ x ∈ Icc (0 : ℝ) period,
          m * |d - c| ≤ |γ d x - γ c x| ∧
          |γ d x - γ c x| ≤ M * |d - c| := by
  choose r m M hr hm hM hloc using thin_local_vertical hb c hc
  let U : ℝ → Set ℝ := fun x => Metric.ball x (r x)
  have hcover : Icc (0 : ℝ) period ⊆ ⋃ x : ℝ, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨s, hs⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) period)).elim_finite_subcover
      U (fun _ => Metric.isOpen_ball) hcover
  have hfin (x : ℝ) (hx : x ∈ Icc (0 : ℝ) period) :
      ∃ i ∈ s, dist x i < r i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact ⟨i, his, Metric.mem_ball.mp hxi⟩
  obtain ⟨i₀, hi₀, _⟩ := hfin 0 ⟨le_rfl, thin_period_pos.le⟩
  have hne : s.Nonempty := ⟨i₀, hi₀⟩
  obtain ⟨a, _, ha⟩ := s.exists_min_image r hne
  obtain ⟨b, _, hb'⟩ := s.exists_min_image m hne
  obtain ⟨e, _, he⟩ := s.exists_max_image M hne
  refine ⟨r a, m b, M e, hr a, hm b, hM e, ?_⟩
  intro d hd hdc x hx
  obtain ⟨i, hi, hxi⟩ := hfin x hx
  obtain ⟨hlo, hup⟩ := hloc i x d hd hxi (hdc.trans_le (ha i hi))
  exact ⟨(mul_le_mul_of_nonneg_right (hb' i hi) (abs_nonneg _)).trans hlo,
    hup.trans (mul_le_mul_of_nonneg_right (he i hi) (abs_nonneg _))⟩

private lemma thin_uniform_vertical {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (hD : IsOpen D)
    (hper : ∀ c ∈ D, Function.Periodic (γ c) period)
    (hb : LocalBiLip D γ) (c : ℝ) (hc : c ∈ D) :
    ∃ δ m M : ℝ, 0 < δ ∧ 0 < m ∧ 0 < M ∧
      ∀ d : ℝ, |d - c| < δ → d ∈ D ∧ ∀ x : ℝ,
        m * |d - c| ≤ |γ d x - γ c x| ∧
        |γ d x - γ c x| ≤ M * |d - c| := by
  obtain ⟨R, m, M, hR, hm, hM, hbound⟩ :=
    thin_compact_vertical hb c hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD c hc
  refine ⟨min ε R, m, M, lt_min hε hR, hm, hM, ?_⟩
  intro d hdc
  have hd : d ∈ D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact hdc.trans_le (min_le_left _ _)
  refine ⟨hd, ?_⟩
  intro x
  obtain ⟨y, hy, hperiodic⟩ := thin_reduce_base x
  rw [← hperiodic (γ d) (hper d hd), ← hperiodic (γ c) (hper c hc)]
  exact hbound d hd (hdc.trans_le (min_le_right _ _)) y hy

theorem thin_of_localBiLip {D : Set ℝ} {γ : ℝ → ℝ → ℝ} (hD : IsOpen D)
    (hper : ∀ c ∈ D, Function.Periodic (γ c) period)
    (hb : LocalBiLip D γ) (c : ℝ) (hc : c ∈ D) : Thin D γ c := by
  obtain ⟨δ, m, M, hδ, hm, hM, hbound⟩ :=
    thin_uniform_vertical hD hper hb c hc
  let a : ℕ → ℝ := fun j => c + δ / ((j : ℝ) + 2)
  have ha (j : ℕ) : 0 < a j - c ∧ a j - c < δ := by
    dsimp [a]
    rw [add_sub_cancel_left]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    exact ⟨div_pos hδ (by linarith), div_lt_self hδ (by linarith)⟩
  have hdist (j : ℕ) : |a j - c| < δ := by
    rw [abs_of_pos (ha j).1]
    exact (ha j).2
  have hanti : StrictAnti a := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hdiv : δ / ((j : ℝ) + 2) < δ / ((i : ℝ) + 2) :=
      div_lt_div_of_pos_left hδ (by positivity) (by linarith)
    dsimp [a]
    linarith only [hdiv]
  have haD (j : ℕ) : a j ∈ D := (hbound (a j) (hdist j)).1
  have hbnd (j : ℕ) (x : ℝ) :
      m * |a j - c| ≤ |γ (a j) x - γ c x| ∧
      |γ (a j) x - γ c x| ≤ M * |a j - c| :=
    (hbound (a j) (hdist j)).2 x
  refine ⟨a, M / m, hanti.injective, ?_, ?_, div_pos hM hm, ?_⟩
  · intro j
    exact ⟨haD j, ne_of_gt (sub_pos.mp (ha j).1)⟩
  · refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M * δ / ε)
    filter_upwards [eventually_ge_atTop N] with j hj
    intro x
    have hj' : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hden : M * δ / ε < (j : ℝ) + 2 := by
      linarith only [hN, hj']
    have hup : M * |a j - c| < ε := by
      rw [abs_of_pos (ha j).1]
      dsimp [a]
      rw [add_sub_cancel_left, ← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ) + 2)).mpr
      rw [mul_comm ε]
      exact (div_lt_iff₀ hε).mp hden
    have hlt : |γ (a j) x - γ c x| < ε :=
      (hbnd j x).2.trans_lt hup
    rw [Real.dist_eq]
    first
    | exact hlt
    | rw [abs_sub_comm]
      exact hlt
  · intro j x y
    calc
      |γ (a j) x - γ c x| ≤ M * |a j - c| := (hbnd j x).2
      _ = (M / m) * (m * |a j - c|) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
      _ ≤ (M / m) * |γ (a j) y - γ c y| :=
        mul_le_mul_of_nonneg_left (hbnd j y).1 (div_pos hM hm).le

end TwistBand
