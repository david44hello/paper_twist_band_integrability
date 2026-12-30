-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Poisson
public import TwistBand.FourierAction
public import TwistBand.WaveYoung

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division
open scoped ComplexConjugate
variable {d r v B : ℝ} {N : ℕ} {f g : ℝ → ℂ}
theorem conv_laws (hf : Continuous f) (hp : Function.Periodic f period)
    (hg : Continuous g) : Continuous (conv g f) ∧ Function.Periodic (conv g f) period := by
  constructor
  · have hper : (0 : ℝ) ≤ period := by
      unfold period
      positivity
    have hI : Continuous (fun x : ℝ =>
        ∫ y in Ioc (0 : ℝ) period, g y * f (x - y)) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hK : IsCompact (Icc (x - 1) (x + 1) ×ˢ Icc (0 : ℝ) period) :=
        isCompact_Icc.prod isCompact_Icc
      have hjoint : Continuous (fun p : ℝ × ℝ => ‖g p.2 * f (p.1 - p.2)‖) := by
        fun_prop
      obtain ⟨C, hC⟩ := (hK.image hjoint).bddAbove
      change Tendsto (fun z : ℝ =>
          ∫ y in Ioc (0 : ℝ) period, g y * f (z - y))
        (𝓝 x) (𝓝 (∫ y in Ioc (0 : ℝ) period, g y * f (x - y)))
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => C) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun z => ?_
        have hc : Continuous (fun y : ℝ => g y * f (z - y)) := by
          fun_prop
        exact hc.aestronglyMeasurable
      · filter_upwards [Icc_mem_nhds (show x - 1 < x by linarith)
            (show x < x + 1 by linarith)] with z hz
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact hC ⟨(z, y), ⟨hz, ⟨hy.1.le, hy.2⟩⟩, rfl⟩
      · exact (continuous_const : Continuous (fun _ : ℝ => C)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      · refine ae_of_all _ fun y => ?_
        have hc : Continuous (fun z : ℝ => g y * f (z - y)) := by
          fun_prop
        exact hc.continuousAt
    change Continuous (fun x : ℝ =>
      (∫ y in (0 : ℝ)..period, g y * f (x - y)) / (period : ℂ))
    simp only [intervalIntegral.integral_of_le hper]
    exact hI.div_const (period : ℂ)
  · intro x
    have hshift : ∀ y : ℝ, f (x + period - y) = f (x - y) := by
      intro y
      rw [show x + period - y = x - y + period by ring]
      exact hp (x - y)
    simp only [conv, hshift]

end Poisson

end TwistBand
