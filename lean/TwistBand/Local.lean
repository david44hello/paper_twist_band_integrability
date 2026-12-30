-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Action
public import TwistBand.Thin
public import TwistBand.PhaseNormalize
public import TwistBand.ShiftChart
public import TwistBand.CompatibleAtlas

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem normalized_atlas {F : Plane → Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (h : ∀ c ∈ D, IntegrableNear F D γ c) : Nonempty (Atlas F D γ) := by
  have loc (i : D) : ∃ (J T : Set ℝ) (Φ : Plane → Plane),
      J ⊆ D ∧ i.val ∈ J ∧ FrequencyChart F J γ T Φ ∧ ∀ t ∈ T, chartBase Φ t 0 = 0 := by
    obtain ⟨J,sub,_,hc,T,Φ,H,_⟩ := h i i.property
    obtain ⟨w, hw, he⟩ := phase_at_zero H.interval.op H.analytic H.speed H.onto
    obtain ⟨Ψ, hΨ, h0⟩ := normalize_frequency_chart H w hw he
    exact ⟨J,T,Ψ,sub,hc,hΨ,h0⟩
  choose J T Φ H using loc
  exact ⟨⟨J,T,Φ,fun i => (H i).1,fun i => (H i).2.1,
    fun i => (H i).2.2.1,fun i => (H i).2.2.2⟩⟩

end TwistBand
