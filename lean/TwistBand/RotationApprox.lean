-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.WaveDerivative
public import TwistBand.Project
public import TwistBand.DivisionShift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
open Cutoff Spectral in
theorem approximate_trace {f : ℝ → ℝ} (hf : admissibleInput f) {ε : ℝ} (he : 0 < ε) :
    ∃ (χ : ℝ → ℝ) (s : ℝ), 0 < s ∧
      (∀ z, filterPoly χ s f (conj z) = conj (filterPoly χ s f z)) ∧
      ∀ z ∈ strip s, ‖filterPoly χ s f z - Complex.ofReal (f z.re)‖ ≤ ε := by
  obtain ⟨χ, K, g, h⟩ := exists_cutoff_kernel
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, happ⟩ := (hpos.and (uniform_approx h hf ε he)).exists
  have hpoly : convolve K s f = filterPoly χ s f :=
    multiplier_identity h s hs f hf
  refine ⟨χ, s, hs, ?_, ?_⟩
  · apply symmetry_of_real_axis (trig_laws (trig_filterPoly χ hs f)).1
    intro x
    rw [← hpoly, convolution_axis h s hf x, Complex.conj_ofReal]
  · rw [← hpoly]
    exact happ

end Joint

end TwistBand
