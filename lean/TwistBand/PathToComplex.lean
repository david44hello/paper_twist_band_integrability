-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import TwistBand.CenterGauge
public import TwistBand.CenterAnalytic
public import TwistBand.CenterOffsets
public import TwistBand.PathPeriodic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma transfer_strip_convex (r : ℝ) : Convex ℝ (openStrip r) := by
  intro x hx y hy a b ha hb hab
  change |x.im| < r at hx
  change |y.im| < r at hy
  change |(a • x + b • y).im| < r
  have hi : Convex ℝ (Ioo (-r) r) := by
    apply convex_Ioo
  have hx' : x.im ∈ Ioo (-r) r := abs_lt.mp hx
  have hy' : y.im ∈ Ioo (-r) r := abs_lt.mp hy
  have hsmul (t : ℝ) (z : ℂ) : (t • z).im = t • z.im := by
    exact map_smul Complex.imCLM t z
  rw [abs_lt, Complex.add_im, hsmul, hsmul]
  exact hi hx' hy' ha hb hab

private lemma transfer_frequently_eq {f g : ℂ → ℂ}
    (he : ∀ x : ℝ, f x = g x) :
    ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
  intro h
  have hn : {z : ℂ | z ∈ ({0} : Set ℂ)ᶜ → f z ≠ g z} ∈ 𝓝 (0 : ℂ) := by
    exact eventually_nhdsWithin_iff.mp h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hp : 0 < ε / 2 := half_pos hε
  have hm : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp]
    exact half_lt_self hε
  have hne : ((ε / 2 : ℝ) : ℂ) ∈ ({0} : Set ℂ)ᶜ := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff,
      Complex.ofReal_eq_zero] using hp.ne'
  have hbad : ((ε / 2 : ℝ) : ℂ) ∈ ({0} : Set ℂ)ᶜ →
      f ((ε / 2 : ℝ) : ℂ) ≠ g ((ε / 2 : ℝ) : ℂ) := hball hm
  exact hbad hne (he (ε / 2))

theorem analytic_transfer {f g : ℂ → ℂ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (openStrip r)) (hg : AnalyticOnNhd ℂ g (openStrip r))
    (he : ∀ x : ℝ, f x = g x) : EqOn f g (openStrip r) := by
  have h0 : (0 : ℂ) ∈ openStrip r := by
    simpa [openStrip] using hr
  have hc : IsPreconnected (openStrip r) :=
    (transfer_strip_convex r).isPreconnected
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hc h0
    (transfer_frequently_eq he)

end Node

end TwistBand
