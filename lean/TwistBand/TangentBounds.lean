-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tangents
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

theorem iterated_bounds {f V : ℝ → ℝ} {α : ℝ} (h : BaseConjugacy f α V) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ orbitBounds f m M := by
  obtain ⟨_, ⟨m, M, hm, hM, hs⟩, hsurj, hf⟩ := h
  have hmono : StrictMono V := by
    intro a b hab
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos hm (sub_pos.mpr hab))
      (hs a b hab.le).1)
  have hiter : ∀ n : ℕ, ∃ t : ℝ, ∀ a : ℝ, f^[n] (V a) = V (a + t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro a
      simp
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + α, ?_⟩
      intro a
      rw [Function.iterate_succ_apply', ht, hf, add_assoc]
  refine ⟨m / M, M / m, div_pos hm hM, div_pos hM hm, ?_⟩
  intro n x y hxy
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  have hab : a ≤ b := hmono.le_iff_le.mp hxy
  obtain ⟨t, ht⟩ := hiter n
  rw [ht b, ht a]
  obtain ⟨hlo, hhi⟩ := hs a b hab
  have hshift := hs (a + t) (b + t) (add_le_add hab (le_refl t))
  rw [add_sub_add_right_eq_sub] at hshift
  constructor
  · calc
      m / M * (V b - V a) ≤ m / M * (M * (b - a)) :=
        mul_le_mul_of_nonneg_left hhi (div_pos hm hM).le
      _ = m * (b - a) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']
      _ ≤ V (b + t) - V (a + t) := hshift.1
  · calc
      V (b + t) - V (a + t) ≤ M * (b - a) := hshift.2
      _ = M / m * (m * (b - a)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']
      _ ≤ M / m * (V b - V a) :=
        mul_le_mul_of_nonneg_left hlo (div_pos hM hm).le

private theorem periodic_positive_lower_bound {g : ℝ → ℝ}
    (hc : Continuous g) (hp : Function.Periodic g period)
    (hpos : ∀ x, 0 < g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ g x := by
  have hper : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hne : (Icc (0 : ℝ) period).Nonempty :=
    ⟨0, le_rfl, hper.le⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  refine ⟨g a, hpos a, ?_⟩
  intro x
  let k : ℤ := ⌊x / period⌋
  have hk₁ : (k : ℝ) ≤ x / period := Int.floor_le _
  have hk₂ : x / period < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hmem : x - k • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hper).mp hk₁)
    · have hlt := (div_lt_iff₀ hper).mp hk₂
      linarith
  have heq : g x = g (x - k • period) := by
    simpa only [sub_add_cancel] using (hp.zsmul k) (x - k • period)
  rw [heq]
  apply ha
  exact hmem

theorem lower_twist_graph {F : Plane → Plane} {U : Set Plane} {γ : ℝ → ℝ}
    (h : Twist F U) (hu : graphIn U γ) (hg : InvariantGraph F γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ dp (Prod.fst ∘ F) (onGraph γ x) := by
  have hF : AnalyticOnNhd ℝ (Prod.fst ∘ F) U := by
    intro z hz
    have hfst : AnalyticAt ℝ (Prod.fst : Plane → ℝ) (F z) := by
      change AnalyticAt ℝ (⇑(ContinuousLinearMap.fst ℝ ℝ ℝ)) (F z)
      apply ContinuousLinearMap.analyticAt
    exact hfst.comp (h.analytic z hz)
  have hdp := (partials_analytic h.domain hF).2
  let g : ℝ → ℝ := fun x => dp (Prod.fst ∘ F) (onGraph γ x)
  have hc : Continuous g := by
    have hgraph : Continuous (onGraph γ) := continuous_id.prodMk hg.1
    rw [continuous_iff_continuousAt]
    intro x
    have hd : ContinuousAt (dp (Prod.fst ∘ F)) (onGraph γ x) :=
      (hdp _ (hu x)).continuousAt
    exact hd.comp hgraph.continuousAt
  have hp : Function.Periodic g period := by
    intro x
    change dp (Prod.fst ∘ F) (x + period, γ (x + period)) =
      dp (Prod.fst ∘ F) (x, γ x)
    rw [hg.2.1 x]
    have hslice : Continuous (fun p : ℝ => (x, p)) :=
      continuous_const.prodMk continuous_id
    have hmem : ∀ᶠ p in 𝓝 (γ x), (x, p) ∈ U :=
      (hslice.tendsto (γ x)) (h.domain.mem_nhds (hu x))
    have heq : (fun p : ℝ => (F (x + period, p)).1) =ᶠ[𝓝 (γ x)]
        (fun p : ℝ => (F (x, p)).1 + period) := by
      filter_upwards [hmem] with p hp
      exact congrArg Prod.fst (h.equivariant (x, p) hp)
    change deriv (fun p : ℝ => (F (x + period, p)).1) (γ x) =
      deriv (fun p : ℝ => (F (x, p)).1) (γ x)
    rw [heq.deriv_eq, deriv_add_const]
  have hpos : ∀ x, 0 < g x := by
    intro x
    exact h.positive _ (hu x)
  exact periodic_positive_lower_bound hc hp hpos

end TwistBand
