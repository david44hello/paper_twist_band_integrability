-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma slope_distance {V : ℝ → ℝ} {m M : ℝ}
    (hm : 0 < m)
    (hs : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ V y - V x ∧ V y - V x ≤ M * (y - x))
    (x y : ℝ) :
    m * |x - y| ≤ |V x - V y| ∧ |V x - V y| ≤ M * |x - y| := by
  have forward : ∀ a b : ℝ, a ≤ b →
      m * |b - a| ≤ |V b - V a| ∧ |V b - V a| ≤ M * |b - a| := by
    intro a b hab
    have h := hs a b hab
    have hn : 0 ≤ V b - V a :=
      (mul_nonneg hm.le (sub_nonneg.mpr hab)).trans h.1
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg hn]
    exact h
  rcases le_total y x with h | h
  · exact forward y x h
  · rw [abs_sub_comm x y, abs_sub_comm (V x) (V y)]
    exact forward x y h

private lemma conjugate_lipschitz {f V : ℝ → ℝ} {α : ℝ}
    (hv : BaseConjugacy f α V) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, |f x - f y| ≤ B * |x - y| := by
  obtain ⟨_, ⟨m, M, hm, hM, hs⟩, honto, hconj⟩ := hv
  refine ⟨M / m, div_pos hM hm, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := honto x
  obtain ⟨v, rfl⟩ := honto y
  rw [hconj, hconj]
  have hu := (slope_distance hm hs (u + α) (v + α)).2
  rw [add_sub_add_right_eq_sub] at hu
  have hl := (slope_distance hm hs u v).1
  calc
    |V (u + α) - V (v + α)| ≤ M * |u - v| := hu
    _ = M / m * (m * |u - v|) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
    _ ≤ M / m * |V u - V v| :=
      mul_le_mul_of_nonneg_left hl (div_pos hM hm).le

private lemma linear_error_bound (L : Plane →L[ℝ] ℝ) {B u v d : ℝ}
    (hp : 0 < L (0, 1))
    (hd : |d| ≤ B * |u|)
    (he : ‖d - L (u, v)‖ ≤ L (0, 1) / 2 * ‖((u, v) : Plane)‖) :
    |v| ≤ (B + |L (1, 0)| + L (0, 1) / 2) / (L (0, 1) / 2) * |u| := by
  have hpair : ((u, v) : Plane) =
      u • ((1, 0) : Plane) + v • ((0, 1) : Plane) := by
    ext <;> simp
  have hL : L (u, v) = u * L (1, 0) + v * L (0, 1) := by
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hn : ‖((u, v) : Plane)‖ ≤ |u| + |v| := by
    change max ‖u‖ ‖v‖ ≤ |u| + |v|
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have he' : |d - L (u, v)| ≤ L (0, 1) / 2 * (|u| + |v|) := by
    rw [← Real.norm_eq_abs]
    exact he.trans (mul_le_mul_of_nonneg_left hn (half_pos hp).le)
  have htri (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using dist_triangle a 0 b
  have ht : |v| * L (0, 1) ≤
      |d| + |u| * |L (1, 0)| + |d - L (u, v)| := by
    calc
      |v| * L (0, 1) = |v * L (0, 1)| := by
        rw [abs_mul, abs_of_pos hp]
      _ = |d - u * L (1, 0) - (d - L (u, v))| := by
        rw [hL]
        congr 1
        ring
      _ ≤ |d - u * L (1, 0)| + |d - L (u, v)| := htri _ _
      _ ≤ |d| + |u * L (1, 0)| + |d - L (u, v)| :=
        add_le_add (htri _ _) le_rfl
      _ = |d| + |u| * |L (1, 0)| + |d - L (u, v)| := by
        rw [abs_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hp)]
  linarith only [ht, hd, he']

private def LocalEstimate (g : ℝ → ℝ) (K x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, |g y - g x| ≤ K * |y - x|

private lemma graph_local_estimate {F : Plane → Plane} {γ : ℝ → ℝ} {U : Set Plane}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    {B : ℝ} (hB : 0 < B)
    (hf : ∀ x y, |successor F γ x - successor F γ y| ≤ B * |x - y|)
    (x : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, LocalEstimate γ K y := by
  let A : Plane → ℝ := Prod.fst ∘ F
  let G : ℝ → Plane := fun t => (t, γ t)
  have hF : ContDiffAt ℝ 1 F (G x) :=
    (h.analytic (G x) (hu x)).contDiffAt
  have hA : ContDiffAt ℝ 1 A (G x) := by
    exact contDiff_fst.contDiffAt.comp (G x) hF
  let L : Plane →L[ℝ] ℝ := fderiv ℝ A (G x)
  have hAd : DifferentiableAt ℝ A (G x) :=
    hA.differentiableAt (by simp)
  have hL : HasStrictFDerivAt A L (G x) :=
    hA.hasStrictFDerivAt hAd.hasFDerivAt (by simp)
  have hvert : HasDerivAt (fun t : ℝ => (x, t)) ((0, 1) : Plane) (γ x) := by
    exact (hasDerivAt_const (γ x) x).prodMk (hasDerivAt_id' (γ x))
  have hdp : dp A (G x) = L (0, 1) := by
    exact (hL.hasFDerivAt.comp_hasDerivAt (γ x) hvert).deriv
  have hp : 0 < L (0, 1) := by
    rw [← hdp]
    exact h.positive (G x) (hu x)
  have ho : Asymptotics.IsLittleO (𝓝 (G x, G x))
      (fun q : Plane × Plane => A q.1 - A q.2 - L (q.1 - q.2))
      (fun q : Plane × Plane => q.1 - q.2) := by
    first
    | exact hL.isLittleO
    | exact hasStrictFDerivAt_iff_isLittleO.mp hL
    | exact hasFDerivAtFilter_iff_isLittleO.mp hL
    | exact hL.hasFDerivAtFilter.isLittleO
  have hG : Continuous G := continuous_id.prodMk hg.1
  have hG₂ : Continuous (fun q : ℝ × ℝ => (G q.1, G q.2)) :=
    (hG.comp continuous_fst).prodMk (hG.comp continuous_snd)
  have he : {q : ℝ × ℝ |
      ‖A (G q.1) - A (G q.2) - L (G q.1 - G q.2)‖ ≤
        L (0, 1) / 2 * ‖G q.1 - G q.2‖} ∈ 𝓝 (x, x) := by
    exact (hG₂.tendsto (x, x)).eventually (ho.def (half_pos hp))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨(B + |L (1, 0)| + L (0, 1) / 2) / (L (0, 1) / 2),
    by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  unfold LocalEstimate
  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with w hw
  have hwy : (w, y) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hw) (Metric.mem_ball.mp hy)
  exact linear_error_bound L (v := γ w - γ y) hp (hf w y) (hball hwy)

private lemma compact_local_estimate {g : ℝ → ℝ}
    (hloc : ∀ x : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, LocalEstimate g K y) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc 0 period, LocalEstimate g K x := by
  classical
  choose C hC hc using hloc
  let W : ℝ → Set ℝ := fun x => interior {y | LocalEstimate g (C x) y}
  have hW : ∀ x, IsOpen (W x) := fun _ => isOpen_interior
  have hcover : Icc 0 period ⊆ ⋃ x : ℝ, W x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hc x)⟩
  obtain ⟨s, hs⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) period)).elim_finite_subcover W hW hcover
  have hsum : 0 ≤ ∑ x ∈ s, C x :=
    Finset.sum_nonneg (fun x _ => (hC x).le)
  refine ⟨(∑ x ∈ s, C x) + 1, by linarith, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hxs, hyx⟩ := mem_iUnion.mp hx
  have hle : C x ≤ ∑ z ∈ s, C z :=
    Finset.single_le_sum (f := C) (fun z _ => (hC z).le) hxs
  have hle' : C x ≤ (∑ z ∈ s, C z) + 1 := by linarith
  have hWsub : W x ⊆ {t : ℝ | LocalEstimate g (C x) t} :=
    interior_subset
  have hyC : LocalEstimate g (C x) y := hWsub hyx
  unfold LocalEstimate at hyC ⊢
  filter_upwards [hyC] with t ht
  exact ht.trans (mul_le_mul_of_nonneg_right hle' (abs_nonneg _))

private lemma periodic_local_estimate {g : ℝ → ℝ} {K : ℝ}
    (hg : Function.Periodic g period)
    (hloc : ∀ x ∈ Icc 0 period, LocalEstimate g K x) :
    ∀ x : ℝ, LocalEstimate g K x := by
  intro x
  have hp : 0 < period := by
    unfold period
    positivity
  let n : ℤ := ⌊x / period⌋
  have hl : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hr : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  let d : ℝ := (-n) • period
  have hd : Function.Periodic g d := hg.zsmul (-n)
  have hx : x + d ∈ Icc 0 period := by
    simp only [d, zsmul_eq_mul, Int.cast_neg, mem_Icc]
    constructor <;> linarith
  have ht : Tendsto (fun y : ℝ => y + d) (𝓝 x) (𝓝 (x + d)) :=
    (show Continuous (fun y : ℝ => y + d) by fun_prop).tendsto x
  have he := hloc (x + d) hx
  unfold LocalEstimate at he ⊢
  filter_upwards [ht.eventually he] with y hy
  change |g (y + d) - g (x + d)| ≤ K * |y + d - (x + d)| at hy
  rw [hd y, hd x, add_sub_add_right_eq_sub] at hy
  exact hy

private lemma estimate_on_interval {g : ℝ → ℝ} {K : ℝ}
    (hg : Continuous g) (hloc : ∀ x : ℝ, LocalEstimate g K x)
    {a b : ℝ} (hab : a ≤ b) :
    |g b - g a| ≤ K * |b - a| := by
  let S : Set ℝ := Icc a b ∩ {t : ℝ | |g t - g a| ≤ K * |t - a|}
  have hclosed : IsClosed {t : ℝ | |g t - g a| ≤ K * |t - a|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hS : IsCompact S := isCompact_Icc.inter_right hclosed
  have ha : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
  obtain ⟨c, hc, hmax⟩ := hS.exists_isMaxOn ⟨a, ha⟩ continuousOn_id
  have hac : a ≤ c := hc.1.1
  have hcb : c ≤ b := hc.1.2
  have hacc : |g c - g a| ≤ K * |c - a| := hc.2
  rcases hcb.eq_or_lt with heq | hlt
  · rw [← heq]
    exact hacc
  have hneigh : {t : ℝ | |g t - g c| ≤ K * |t - c|} ∈ 𝓝 c :=
    hloc c
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hneigh
  obtain ⟨t, hct, ht⟩ :=
    exists_between (lt_min hlt (show c < c + r by linarith))
  have htb : t < b := (lt_min_iff.mp ht).1
  have htr : t < c + r := (lt_min_iff.mp ht).2
  have htc : |g t - g c| ≤ K * |t - c| := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hct)]
    linarith
  have hat : a ≤ t := hac.trans hct.le
  have hts : t ∈ S := by
    refine ⟨⟨hat, htb.le⟩, ?_⟩
    change |g t - g a| ≤ K * |t - a|
    calc
      |g t - g a| ≤ |g t - g c| + |g c - g a| := by
        simpa only [Real.dist_eq] using dist_triangle (g t) (g c) (g a)
      _ ≤ K * |t - c| + K * |c - a| := add_le_add htc hacc
      _ = K * |t - a| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hct.le),
          abs_of_nonneg (sub_nonneg.mpr hac),
          abs_of_nonneg (sub_nonneg.mpr hat)]
        ring
  have hle : t ≤ c := hmax hts
  exact (not_le_of_gt hct hle).elim

theorem graph_lipschitz {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ} {U : Set Plane}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ)
    (hv : BaseConjugacy (successor F γ) α V) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y, |γ x - γ y| ≤ K * |x-y| := by
  obtain ⟨B, hB, hf⟩ := conjugate_lipschitz hv
  obtain ⟨K, hK, hcompact⟩ :=
    compact_local_estimate (graph_local_estimate h hu hg hB hf)
  have hlocal := periodic_local_estimate hg.2.1 hcompact
  refine ⟨K, hK, ?_⟩
  intro x y
  rcases le_total y x with hyx | hxy
  · exact estimate_on_interval hg.1 hlocal hyx
  · rw [abs_sub_comm (γ x) (γ y), abs_sub_comm x y]
    exact estimate_on_interval hg.1 hlocal hxy

end TwistBand
