-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Converse
public import TwistBand.RotationOrder
public import TwistBand.Commuting
public import TwistBand.CompactStep
public import TwistBand.Region

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

/-- A normalized analytic frequency chart at each label of the band. -/
structure Atlas (F : Plane → Plane) (D : Set ℝ) (γ : ℝ → ℝ → ℝ) where
  J : D → Set ℝ
  T : D → Set ℝ
  Φ : D → Plane → Plane
  sub : ∀ i, J i ⊆ D
  center : ∀ i, i.val ∈ J i
  chart : ∀ i, FrequencyChart F (J i) γ (T i) (Φ i)
  norm : ∀ i, ∀ t ∈ T i, chartBase (Φ i) t 0 = 0

namespace Atlas

variable {F : Plane → Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}

def steps (a : Atlas F D γ) := ⋃ i, a.T i

def Compatible (a : Atlas F D γ) (ρ : ℝ → ℝ) : Prop :=
  BijOn ρ a.steps D ∧
  ∀ i, ∀ t ∈ a.T i, ρ t ∈ a.J i ∧
    ∀ y, (a.Φ i (y,t)).2 = γ (ρ t) (chartBase (a.Φ i) t y)

def Matches (a : Atlas F D γ) (Φ : Plane → Plane) : Prop :=
  ∀ i, EqOn Φ (a.Φ i) (cylinder (a.T i))

theorem base_conjugacy (a : Atlas F D γ) (i : D) (t : ℝ) (ht : t ∈ a.T i)
    (c : ℝ) (hc : ∀ y, (a.Φ i (y,t)).2 = γ c (chartBase (a.Φ i) t y)) :
    BaseConjugacy (successor F (γ c)) t (chartBase (a.Φ i) t) := by
  have h := a.chart i
  have hana : AnalyticOnNhd ℝ (chartBase (a.Φ i) t) univ := by
    intro y _
    have hp : AnalyticAt ℝ (fun u : ℝ => (u,t)) y := analyticAt_id.prod analyticAt_const
    have hΦ : AnalyticAt ℝ (fun u : ℝ => a.Φ i (u,t)) y :=
      AnalyticAt.comp (f := fun u : ℝ => (u,t)) (h.analytic (y,t) ht) hp
    exact AnalyticAt.comp (f := fun u : ℝ => a.Φ i (u,t)) analyticAt_fst hΦ
  refine ⟨h.degree t ht, base_lift_bilipschitz _ hana (h.speed t ht) (h.degree t ht),
    h.onto t ht, ?_⟩
  intro y
  have he : (chartBase (a.Φ i) t y, γ c (chartBase (a.Φ i) t y)) = a.Φ i (y,t) := by
    rw [← hc y]
    rfl
  unfold successor
  rw [he, h.dynamics t ht y]
  rfl

theorem normalized_gluing (a : Atlas F D γ) (ρ : ℝ → ℝ) (hc : a.Compatible ρ) :
    ∃ Φ, AnalyticOnNhd ℝ Φ (cylinder a.steps) ∧ a.Matches Φ := by
  have hagree : ∀ (i j : D) (y t : ℝ), t ∈ a.T i → t ∈ a.T j →
      Irrational (t/period) → a.Φ i (y,t) = a.Φ j (y,t) := by
    intro i j y t hi hj ht
    have h1 := (hc.2 i t hi).2
    have h2 := (hc.2 j t hj).2
    have hb1 := a.base_conjugacy i t hi (ρ t) h1
    have hb2 := a.base_conjugacy j t hj (ρ t) h2
    obtain ⟨r,hr⟩ := Commuting.exists_translation hb1 hb2 ht
    have inj := (Commuting.baseConjugacy_homeomorph hb2)
    obtain ⟨e,he⟩ := inj
    have h0 : r = 0 := by
      apply e.injective
      rw [he, a.norm j t hj]
      simpa [a.norm i t hi] using (congrFun hr 0).symm
    have hx : chartBase (a.Φ i) t y = chartBase (a.Φ j) t y := by
      simpa [h0] using congrFun hr y
    exact Prod.ext hx (by rw [h1, h2, hx])
  have eqC (T : Set ℝ) : (univ : Set ℝ) ×ˢ T = cylinder T := by ext; simp [cylinder]
  obtain ⟨Φ,ha,he⟩ := BandGlue.exists_analytic_gluing (U := a.steps) a.T a.Φ
    (fun i => (a.chart i).interval.op) (by exact Subset.rfl)
    (fun i => by rw [eqC]; exact (a.chart i).analytic.analyticOn) hagree
  simp only [eqC] at ha he
  exact ⟨Φ,ha,he⟩

end Atlas

end TwistBand
