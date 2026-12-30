-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma periodic_positive_lower_bound {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g period)
    (hpos : ∀ x, 0 < g x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ g x := by
  have hp : 0 < period := by
    unfold period
    positivity
  obtain ⟨y, _, hy⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) hg.continuousOn
  refine ⟨g y, hpos y, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hn' : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  have hx : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have he := hper.zsmul n (x - n • period)
  rw [sub_add_cancel] at he
  rw [he]
  exact hy hx

private lemma uniform_leaf_gap {F : Plane → Plane} {U : Set Plane}
    {D : Set ℝ} {γ : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : Band F U D γ) (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ γ b x - γ a x := by
  apply periodic_positive_lower_bound (g := fun x => γ b x - γ a x)
  · exact (h.leaf b hb).1.sub (h.leaf a ha).1
  · intro x
    change γ b (x + period) - γ a (x + period) = γ b x - γ a x
    rw [(h.leaf b hb).2.1 x, (h.leaf a ha).2.1 x]
  · intro x
    exact sub_pos.mpr (h.order x ha hb hab)

theorem subband {F : Plane → Plane} {U : Set Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    {c : ℝ} (h : Band F U D γ) (hc : c ∈ D) :
    ∃ K : Set ℝ, IsCompact K ∧ OrdConnected K ∧ K ⊆ D ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x p : ℝ, |p - γ c x| ≤ ε → inBand γ K x p := by
  obtain ⟨r, hr, hrD⟩ :=
    Metric.mem_nhds_iff.mp (h.interval.op.mem_nhds hc)
  let a := c - r / 2
  let b := c + r / 2
  have hac : a < c := by
    dsimp [a]
    linarith
  have hcb : c < b := by
    dsimp [b]
    linarith
  have hab : a ≤ b := (hac.trans hcb).le
  have hK : Icc a b ⊆ D := by
    intro t ht
    apply hrD
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨ht₁, ht₂⟩ := ht
    dsimp [a, b] at ht₁ ht₂
    constructor <;> linarith
  have ha : a ∈ D := hK ⟨le_rfl, hab⟩
  have hb : b ∈ D := hK ⟨hab, le_rfl⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := uniform_leaf_gap h ha hc hac
  obtain ⟨ε₂, hε₂, h₂⟩ := uniform_leaf_gap h hc hb hcb
  refine ⟨Icc a b, isCompact_Icc, ordConnected_Icc, hK,
    min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro x p hp
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  have hlo := (min_le_left ε₁ ε₂).trans (h₁ x)
  have hhi := (min_le_right ε₁ ε₂).trans (h₂ x)
  have hp' : p ∈ Icc (γ a x) (γ b x) := by
    constructor
    · linarith only [hl, hlo]
    · linarith only [hu, hhi]
  have hpath : Continuous (fun t : ℝ => (x, t)) := by
    fun_prop
  have hmap : MapsTo (fun t : ℝ => (x, t)) (Icc a b) (cylinder D) := by
    intro t ht
    exact hK ht
  have hparam : ContinuousOn (fun t : ℝ => γ t x) (Icc a b) := by
    exact (h.joint.comp hpath.continuousOn hmap).snd
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hparam hp'
  exact ⟨t, ht, he⟩

end Joint

end TwistBand
