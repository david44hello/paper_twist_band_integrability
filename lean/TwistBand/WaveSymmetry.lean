-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff
open scoped ComplexConjugate

theorem symmetry_of_real_axis {p : ℂ → ℂ} (ha : AnalyticOnNhd ℂ p univ)
    (hr : ∀ x : ℝ, conj (p x) = p x) :
    ∀ z : ℂ, p (conj z) = conj (p z) := by
  let q : ℂ → ℂ := fun z => conj (p (conj z))
  have hd : Differentiable ℂ q := by
    intro z
    have h := (ha (conj z) (mem_univ _)).differentiableAt.hasDerivAt.conj_conj
    simpa [q, Function.comp_def] using h.differentiableAt
  have hq : AnalyticOnNhd ℂ q univ :=
    hd.differentiableOn.analyticOnNhd isOpen_univ
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero] using
          Complex.continuous_ofReal.tendsto (0 : ℝ)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), q z = p z := by
    intro h
    obtain ⟨x, hx⟩ := (ht.eventually h).exists
    exact hx (by simp [q, hr x])
  have heq : EqOn q p univ :=
    hq.eqOn_of_preconnected_of_frequently_eq ha isPreconnected_univ
      (mem_univ (0 : ℂ)) hfreq
  intro z
  simpa [q] using congrArg (fun w : ℂ => conj w) (heq (mem_univ z))

end TwistBand
