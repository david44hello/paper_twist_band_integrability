-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound
public import TwistBand.IrrationalShift
public import TwistBand.BandGlue

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private def phaseShift (w : ℝ → ℝ) (z : Plane) : Plane :=
  (z.1 + w z.2, z.2)

private theorem phaseShift_analyticAt {w : ℝ → ℝ} {z : Plane}
    (hw : AnalyticAt ℝ w z.2) :
    AnalyticAt ℝ (phaseShift w) z := by
  have ht : AnalyticAt ℝ (fun u : Plane => u.2) z := by
    apply (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt
  have hin : AnalyticAt ℝ (fun x : ℝ => (x, (0 : ℝ))) (w z.2) := by
    apply (ContinuousLinearMap.inl ℝ ℝ ℝ).analyticAt
  have hid : AnalyticAt ℝ (fun u : Plane => u) z := by
    apply analyticAt_id
  have hiw : AnalyticAt ℝ (fun x : ℝ => (w x, (0 : ℝ))) z.2 :=
    hin.comp hw
  have hv : AnalyticAt ℝ (fun u : Plane => (w u.2, (0 : ℝ))) z :=
    hiw.comp ht
  have hsum : AnalyticAt ℝ (fun u : Plane => (u.1 + w u.2, u.2 + 0)) z :=
    hid.add hv
  simp only [add_zero] at hsum
  exact hsum

private theorem phaseShift_speed {f : ℝ → ℝ} (a y : ℝ)
    (hpos : 0 < deriv f (y + a)) :
    0 < deriv (fun x => f (x + a)) y := by
  have hd : DifferentiableAt ℝ f (y + a) := by
    by_contra hn
    exact hpos.ne' (deriv_zero_of_not_differentiableAt hn)
  have ht : HasDerivAt (fun x : ℝ => x + a) 1 y :=
    (hasDerivAt_id' y).add_const a
  have hc : HasDerivAt (fun x => f (x + a)) (deriv f (y + a) * 1) y :=
    hd.hasDerivAt.comp y ht
  rw [hc.deriv, mul_one]
  exact hpos

theorem normalize_frequency_chart {F Φ : Plane → Plane} {D T : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (h : FrequencyChart F D γ T Φ) (w : ℝ → ℝ) (hw : AnalyticOnNhd ℝ w T)
    (hzero : ∀ t ∈ T, chartBase Φ t (w t) = 0) :
    ∃ Ψ, FrequencyChart F D γ T Ψ ∧ ∀ t ∈ T, chartBase Ψ t 0 = 0 := by
  have hmaps : MapsTo (phaseShift w) (cylinder T) (cylinder T) := by
    intro z hz
    exact hz
  refine ⟨Φ ∘ phaseShift w, ?_, ?_⟩
  · refine ⟨h.interval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact (h.analytic _ (hmaps hz)).comp
        (phaseShift_analyticAt (z := z) (hw z.2 hz))
    · obtain ⟨G, hG, hleft⟩ := h.inverse
      refine ⟨phaseShift (fun t => -w t) ∘ G, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hg : AnalyticAt ℝ G (Φ (phaseShift w z)) :=
          hG _ ⟨phaseShift w z, hmaps hz, rfl⟩
        have hn : AnalyticAt ℝ (phaseShift (fun t => -w t))
            (G (Φ (phaseShift w z))) := by
          rw [hleft (hmaps hz)]
          exact phaseShift_analyticAt (z := phaseShift w z) (hw z.2 hz).neg
        exact hn.comp hg
      · intro z hz
        change phaseShift (fun t => -w t) (G (Φ (phaseShift w z))) = z
        rw [hleft (hmaps hz)]
        simp [phaseShift, add_assoc]
    · obtain ⟨ρ, hρ, hleaf⟩ := h.leaves
      refine ⟨ρ, hρ, ?_⟩
      intro t ht y
      exact hleaf t ht (y + w t)
    · intro t ht y
      change chartBase Φ t (y + period + w t) =
        chartBase Φ t (y + w t) + period
      rw [add_right_comm y period (w t)]
      exact h.degree t ht (y + w t)
    · intro t ht x
      obtain ⟨y, hy⟩ := h.onto t ht x
      refine ⟨y - w t, ?_⟩
      change chartBase Φ t (y - w t + w t) = x
      rw [sub_add_cancel]
      exact hy
    · intro t ht y
      change 0 < deriv (fun x => chartBase Φ t (x + w t)) y
      exact phaseShift_speed (f := chartBase Φ t) (w t) y
        (h.speed t ht (y + w t))
    · intro t ht y
      change F (Φ (y + w t, t)) = Φ (y + t + w t, t)
      rw [add_right_comm y t (w t)]
      exact h.dynamics t ht (y + w t)
  · intro t ht
    change chartBase Φ t (0 + w t) = 0
    rw [zero_add]
    exact hzero t ht

end TwistBand
