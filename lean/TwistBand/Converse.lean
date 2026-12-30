-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions
public import TwistBand.AnalyticBase

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

/-- Even a single scale with a positive constant excludes every rational step. -/
theorem admissible_irrational {α : ℝ} (h : Admissible α) : Irrational (α / period) := by
  obtain ⟨c, τ, hc, _, scales⟩ := h
  obtain ⟨Q, hQ, lower⟩ := scales 0
  rintro ⟨r, hr⟩
  have hden : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have he : (r.den : ℝ) * α = r.num * period := by
    rw [Rat.cast_def] at hr
    have hh := (div_eq_div_iff hden.ne' period_pos.ne').mp hr
    nlinarith only [hh]
  have hh := lower r.den r.den_pos r.num
  rw [he, sub_self, abs_zero] at hh
  exact (not_lt_of_ge hh) (by positivity)

/-- Restrict an analytic chart to one leaf, keeping its given frequency. -/
theorem FrequencyChart.rotational {F : Plane → Plane} {D T : Set ℝ} {γ : ℝ → ℝ → ℝ}
    {Φ : Plane → Plane} (h : FrequencyChart F D γ T Φ) {c : ℝ} (hc : c ∈ D) :
    Rotational F (γ c) := by
  obtain ⟨ρ,hρ,hleaf⟩ := h.leaves
  obtain ⟨t,ht,rfl⟩ := hρ.surjOn hc
  have hana : AnalyticOnNhd ℝ (chartBase Φ t) Set.univ := by
    intro y _
    have hp : AnalyticAt ℝ (fun u : ℝ => (u,t)) y :=
      analyticAt_id.prod analyticAt_const
    have hΦ : AnalyticAt ℝ (fun u : ℝ => Φ (u,t)) y :=
      AnalyticAt.comp (f := fun u : ℝ => (u,t)) (h.analytic (y,t) ht) hp
    exact AnalyticAt.comp (f := fun u : ℝ => Φ (u,t)) analyticAt_fst hΦ
  refine ⟨t,chartBase Φ t,h.degree t ht,
    base_lift_bilipschitz _ hana (h.speed t ht) (h.degree t ht), h.onto t ht, ?_⟩
  intro y
  have hz : (chartBase Φ t y, γ (ρ t) (chartBase Φ t y)) = Φ (y,t) := by
    rw [← hleaf t ht y]
    rfl
  unfold successor
  rw [hz, h.dynamics t ht y]
  rfl

/-- The converse of Theorem 1.1, including rational leaves. -/
theorem theorem_1_1_converse {F : Plane → Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ} {c : ℝ}
    (h : IntegrableNear F D γ c) : Rotational F (γ c) := by
  obtain ⟨_, _, _, hc, _, _, chart, _⟩ := h
  exact chart.rotational hc

end TwistBand
