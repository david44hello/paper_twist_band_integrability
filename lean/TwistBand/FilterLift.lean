-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Project
public import TwistBand.LiftSpectrum
public import TwistBand.WaveDerivative
public import TwistBand.C1Convolution
public import TwistBand.CutoffLiftLaws
public import TwistBand.ConvolutionDeriv
public import TwistBand.Density

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Spectral Cutoff Row Kernel

/-- A single multiplier provides both the initial analytic lift and the
flat cutoff on Euler errors at a smaller scale. -/
theorem filter_construction {u : ℝ → ℝ} (hc : ContDiff ℝ 1 u) (hl : Lift u) :
    ∃ (g : ℝ → ℝ) (V : ℝ → ℂ → ℂ), Moments g ∧ FilterLift g u V := by
  obtain ⟨χ,K,g,hk⟩ := exists_cutoff_kernel
  have law := multiplier_identity hk
  let V := fun s : ℝ => fun z : ℂ => z + convolve K s (fun x => u x - x) z
  have hp (s : ℝ) (hs : 0 < s) : CutoffLift s (V s) ∧ trace (V s) = smooth g u s :=
    lift_convolution hk law hc.continuous hl hs
  refine ⟨g,V,hk.moments,fun s hs => (hp s hs).1,fun s hs => (hp s hs).2,?_⟩
  intro ε hε
  have hi : admissibleInput (deriv u) := ⟨(contDiff_one_iff_deriv.mp hc).2, lift_deriv_periodic hl⟩
  filter_upwards [uniform_approx hk hi ε hε, self_mem_nhdsWithin] with s he hs
  obtain ⟨hA,_,_,_,hreal,_⟩ := cutoff_lift_laws (hp s hs).1
  have haxis (y : ℝ) : V s y = Complex.ofReal (smooth g u s y) := by
    rw [hreal, (hp s hs).2]
  rw [complex_derivative_convolution hk law u hc hl s hs (V s) hA haxis
    (convolution_derivative hk.moments hc hl s)]
  exact he

end TwistBand
