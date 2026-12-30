-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.JetIdentity
public import TwistBand.JetCoeff
public import TwistBand.JetDerivativePeriodic
public import TwistBand.JetResonance
public import TwistBand.JetFluxRegular
public import TwistBand.JetSlope
public import TwistBand.FieldEuler

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Spectral Joint Division

/-- The zeroth and first Fourier jets vanish at every zero of the
multiplier. The exact equation is needed only at the central parameter. -/
theorem resonant_vanishing {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {a r d : ℝ} {W : Trial} {n : ℤ}
    (gen : Generating F U Ω L) (hd : 0 < d) (hr : 2*d < r)
    (hw : Shape a r d W) (hp : Joint.fits Ω a r d W)
    (hz : ∀ x ∈ openStrip r, eqn L W x a = 0) (hn : wave n a = 1) :
    let f := fun z => coefficient (fun x => E L W x z) n
    f a = 0 ∧ HasDerivAt f 0 (a:ℂ) := by
  have h0 : 0 < r := by linarith
  have mem {y : ℂ} (hy : y ∈ openStrip r) : (y,(a:ℂ)) ∈ closedBox a r d :=
    ⟨(show |y.im| < r from hy).le, by simpa using hd.le⟩
  have hm (x : ℝ) : (x:ℂ) ∈ openStrip r := by simpa [openStrip] using h0
  have incl (x : ℝ) (z : ℂ) (hw : z ∈ Metric.closedBall (a:ℂ) d) :
      ((x:ℂ),z) ∈ closedBox a d d :=
    ⟨by simpa using hd.le,by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw⟩
  have hs := slope_field (show d < r by linarith) hw
  have hh := euler_field gen hw hs hd (by linarith) hp
  have hc : ∀ x : ℝ, ∀ z ∈ Metric.closedBall (a:ℂ) d,
      AnalyticAt ℂ (Function.uncurry (E L W)) (x,z) :=
    fun x z hz => hh.an _ (incl x z hz)
  have hx (x : ℝ) : AnalyticAt ℂ (Function.uncurry W) (x,a) := hw.analytic _ (mem (hm x))
  have ho (x : ℝ) : (W x a, W (x+a:ℝ) a) ∈ Ω := by
    rw [Complex.ofReal_add]; exact hp _ (mem (hm x))
  have hl (z : ℂ) (hz : z ∈ Metric.ball (a:ℂ) d) (x : ℝ) :
      W (x+period:ℝ) z = W x z + period := by
    rw [Complex.ofReal_add]
    exact hw.degree ((x:ℂ),z)
      ⟨by simpa using h0.le,(incl x z (Metric.ball_subset_closedBall hz)).2⟩
  have hper : Function.Periodic (fun x : ℝ => Joint.slope W x a) period := by
    intro x
    change Joint.slope W (x+period:ℝ) a = Joint.slope W x a
    rw [Complex.ofReal_add]
    exact hs.period_eq ((x:ℂ),(a:ℂ)) (incl x a (Metric.mem_closedBall_self hd.le))
  obtain ⟨hJ,hpJ⟩ := flux_trace gen hx ho (hl _ (Metric.mem_ball_self hd)) hper
    (velocity_periodic hd hl)
  have hv (x : ℝ) : deriv (E L W x) a = J L W x a - J L W (x-a:ℝ) a := by
    have hpx : (x:ℂ) + a ∈ openStrip r := by simpa [openStrip] using h0
    have hmx : (x:ℂ) - a ∈ openStrip r := by simpa [openStrip] using h0
    have hb : (W ((x:ℂ)-a) a,W x a) ∈ Ω := by
      simpa only [Complex.ofReal_sub,sub_add_cancel] using ho (x-a)
    have hvz : ∀ᶠ y in 𝓝 (x:ℂ), eqn L W y a = 0 := by
      have hop : IsOpen (openStrip r) := isOpen_lt Complex.continuous_im.abs continuous_const
      filter_upwards [hop.mem_nhds (hm x)] with y hy
      exact hz y hy
    rw [Complex.ofReal_sub]
    exact (variation_at_solution gen (hx x) (hw.analytic _ (mem hpx)) (hw.analytic _ (mem hmx))
      (hp _ (mem (hm x))) hb (slope_parameter (hx x)) hvz).deriv
  constructor
  · have hzero : (fun x : ℝ => E L W x a) = fun _ => 0 := by
      funext x
      change Joint.slope W x a * eqn L W x a = 0
      rw [hz _ (hm x), mul_zero]
    change coefficient (fun x : ℝ => E L W x a) n = 0
    rw [hzero]
    simp [coefficient]
  · have hdiff := coeff_derivative (n:=n) hd hc
    rw [show (fun x : ℝ => deriv (E L W x) a) =
      (fun x : ℝ => J L W x a - J L W (x-a:ℝ) a) from funext hv,
      coeff_backward_zero hn hJ hpJ] at hdiff
    exact hdiff

end Jet

end TwistBand
