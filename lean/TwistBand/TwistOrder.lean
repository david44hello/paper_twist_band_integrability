-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem vertical_twist_on_interval {U : Set Plane} {F : Plane → Plane} (h : Twist F U)
    (W : Set Plane) (hw : W ⊆ U)
    (hi : ∀ x : ℝ, Set.OrdConnected {p : ℝ | (x,p) ∈ W}) :
    IsVerticalTwist F W := by
  intro x p q hp hq hpq
  let f : ℝ → ℝ := fun t => (F (x,t)).1
  have hseg : Icc p q ⊆ {t : ℝ | (x,t) ∈ W} :=
    (hi x).out hp hq
  have hd : ∀ t ∈ Icc p q, 0 < deriv f t := by
    intro t ht
    exact h.positive (x,t) (hw (hseg ht))
  have hcont : ContinuousOn f (Icc p q) := by
    intro t ht
    have hdiff : DifferentiableAt ℝ f t := by
      by_contra hn
      exact (hd t ht).ne' (deriv_zero_of_not_differentiableAt hn)
    exact hdiff.continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc p q) :=
    strictMonoOn_of_deriv_pos (convex_Icc p q) hcont
      (fun t ht => hd t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq

private theorem twist_period_pos : 0 < period := by
  unfold period
  exact mul_pos (by norm_num) Real.pi_pos

private theorem periodic_predicate_of_Icc {P : ℝ → Prop}
    (hp : Function.Periodic P period)
    (hP : ∀ x ∈ Icc (0 : ℝ) period, P x) (x : ℝ) : P x := by
  let n : ℤ := ⌊x / period⌋
  have hlo : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ twist_period_pos).mp (Int.floor_le (x / period))
  have hhi : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ twist_period_pos).mp (Int.lt_floor_add_one (x / period))
  have he : P (x - n • period + n • period) = P (x - n • period) :=
    hp.zsmul n (x - n • period)
  rw [sub_add_cancel] at he
  rw [he]
  apply hP
  rw [zsmul_eq_mul]
  constructor
  · exact sub_nonneg.mpr hlo
  · linarith only [hhi]

private theorem uniform_band_on_Icc {U : Set Plane} (ho : IsOpen U)
    (γ : ℝ → ℝ) (hg : graphIn U γ) (hc : Continuous γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0 : ℝ) period,
      ∀ p : ℝ, |p - γ x| < δ → (x,p) ∈ U := by
  classical
  let G : ℝ → Plane := fun x => (x, γ x)
  have hG : Continuous G := continuous_id.prodMk hc
  have hK : IsCompact (G '' Icc (0 : ℝ) period) :=
    isCompact_Icc.image hG
  have hball : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ Metric.ball (G x) r ⊆ U := by
    intro x
    exact Metric.isOpen_iff.mp ho (G x) (hg x)
  choose r hr hru using hball
  let B : ℝ → Set Plane := fun x => Metric.ball (G x) (r x / 2)
  have hcover : G '' Icc (0 : ℝ) period ⊆ ⋃ i : ℝ, B i := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr x))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B
    (fun _ => Metric.isOpen_ball) hcover
  have hsne : s.Nonempty := by
    have hzero : G 0 ∈ G '' Icc (0 : ℝ) period :=
      mem_image_of_mem G ⟨le_rfl, twist_period_pos.le⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hzero)
    obtain ⟨his, _⟩ := mem_iUnion.mp hi
    exact ⟨i, his⟩
  obtain ⟨j, _, hmin⟩ := s.exists_min_image r hsne
  refine ⟨r j / 2, half_pos (hr j), ?_⟩
  intro x hx p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_image_of_mem G hx))
  obtain ⟨his, hnear⟩ := mem_iUnion.mp hi
  have hnear' : dist (G x) (G i) < r i / 2 :=
    Metric.mem_ball.mp hnear
  have hdist : dist (x,p) (G x) < r j / 2 := by
    change max (dist x x) (dist p (γ x)) < r j / 2
    rw [dist_self, Real.dist_eq]
    exact max_lt (half_pos (hr j)) hp
  apply hru i
  apply Metric.mem_ball.mpr
  refine lt_of_le_of_lt (dist_triangle (x,p) (G x) (G i)) ?_
  linarith only [hdist, hnear', hmin i his]

theorem vertical_twist_near_graph {U : Set Plane} {F : Plane → Plane} (h : Twist F U)
    (γ : ℝ → ℝ) (hg : graphIn U γ) (hc : Continuous γ)
    (hp : Function.Periodic γ period) :
    ∃ δ : ℝ, 0 < δ ∧ IsVerticalTwist F {z : Plane | |z.2 - γ z.1| < δ} ∧
      {z : Plane | |z.2 - γ z.1| < δ} ⊆ U := by
  obtain ⟨δ, hδ, hband⟩ := uniform_band_on_Icc h.domain γ hg hc
  let P : ℝ → Prop := fun x => ∀ p : ℝ, |p - γ x| < δ → (x,p) ∈ U
  have hper : Function.Periodic P period := by
    intro x
    dsimp only [P]
    rw [hp x]
    apply propext
    constructor
    · intro H p ht
      exact (h.periodic (x,p)).mp (H p ht)
    · intro H p ht
      exact (h.periodic (x,p)).mpr (H p ht)
  have hsub : {z : Plane | |z.2 - γ z.1| < δ} ⊆ U := by
    rintro ⟨x,p⟩ hxp
    have hall : P x := periodic_predicate_of_Icc hper hband x
    exact hall p hxp
  refine ⟨δ, hδ, vertical_twist_on_interval h _ hsub ?_, hsub⟩
  intro x
  constructor
  intro a ha b hb t ht
  change |a - γ x| < δ at ha
  change |b - γ x| < δ at hb
  change |t - γ x| < δ
  have hleft := (abs_lt.mp ha).1
  have hright := (abs_lt.mp hb).2
  exact abs_lt.mpr
    ⟨by linarith only [hleft, ht.1], by linarith only [hright, ht.2]⟩

end TwistBand
