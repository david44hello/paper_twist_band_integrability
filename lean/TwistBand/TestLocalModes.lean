-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestAssembly

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma modes_analytic_slice {a r d : ℝ} {A : Trial} {z : ℂ}
    (hA : Joint.Field a r d A) (hz : ‖z - (a : ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (Joint.sectionAt A z) (strip r) := by
  intro y hy
  let f : ℂ → ComplexPlane := fun x => (x, z)
  have hpair : AnalyticAt ℂ f y := by
    have hi : AnalyticAt ℂ (fun x : ℂ => x) y := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => z) y := analyticAt_const
    first
    | exact hi.prodMk hc
    | exact hi.prod hc
    | unfold f
      fun_prop
  have ha : AnalyticAt ℂ (Function.uncurry A) (f y) :=
    hA.analytic (y, z) ⟨hy, hz⟩
  change AnalyticAt ℂ ((Function.uncurry A) ∘ f) y
  exact ha.comp hpair

private lemma modes_continuous_axis {a r d : ℝ} {A : Trial} {z : ℂ}
    (hr : 0 ≤ r) (hA : Joint.Field a r d A) (hz : ‖z - (a : ℂ)‖ ≤ d) :
    Continuous (fun y : ℝ => A y z) := by
  have ha := modes_analytic_slice hA hz
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hx : (x : ℂ) ∈ strip r := by
    simpa [strip] using hr
  have hi : ContinuousAt (fun y : ℝ => (y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt
  exact (ha _ hx).continuousAt.tendsto.comp hi.tendsto

theorem modes_at_point {a d D r τ : ℝ} {R G X Y E : Trial} {H : Modes} {I : ℤ → ℂ}
    (data : DivisionData (reflection R) H I α d η K Q)
    (hr : 0 < r) (ht : 0 < τ) (hd : d ≤ D) (hc : |a-α| < d)
    (hR : Joint.Field α r D R) (hG : Joint.Field a r τ G)
    (hX : Joint.Field a r τ X) (hY : Joint.Field a r τ Y)
    (hz : ∀ x : ℝ, E x a = 0)
    (hj : ∀ k : ℤ, wave k a = 1 → HasDerivAt (coeffs E k) 0 (a:ℂ))
    (hlocal : ∀ᶠ z in 𝓝 (a:ℂ), ∀ y : ℝ,
      E y z = backward (Joint.sectionAt G z + Joint.sectionAt X z) z y + R y z + Y y z)
    (n : ℤ) (hn : n ∈ support (K*Q)) :
    Equations a n (I (-n)) (H (-n)) (coeffs G n) (coeffs X n) (coeffs Y n) (coeffs E n) := by
  have ha : (a : ℂ) ∈ Metric.ball (α : ℂ) d := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hc
  have hnear : ∀ᶠ z in 𝓝 (a : ℂ),
      z ∈ Metric.closedBall (α : ℂ) d ∧ ‖z - (α : ℂ)‖ ≤ D := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with z hz'
    refine ⟨Metric.ball_subset_closedBall hz', ?_⟩
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz').le.trans hd
  have hsmall : ∀ᶠ z in 𝓝 (a : ℂ),
      ‖z - (a : ℂ)‖ ≤ τ ∧ |z.im| ≤ r := by
    filter_upwards [Metric.ball_mem_nhds (a : ℂ) (lt_min ht hr)] with z hz'
    have hb : ‖z - (a : ℂ)‖ ≤ min τ r := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz').le
    obtain ⟨hzτ, hzr⟩ := le_min_iff.mp hb
    refine ⟨hzτ, ?_⟩
    simpa using (Complex.abs_im_le_norm (z - (a : ℂ))).trans hzr
  have hmode := data.modes (-n) (retained_mode hn).2
  have hcenter : (a : ℂ) ∈ Metric.closedBall (a : ℂ) 0 := by
    simp
  have hjet := root_compatible (V := E) (a := a) hz hj n
    (root_criterion n (a : ℂ)).mp
  refine local_equations (R := coeffs R n)
    (hmode.an _ (Metric.ball_subset_closedBall ha)).differentiableAt
    (Projected.input_analytic ht hr.le hG n _ hcenter).differentiableAt
    (Projected.input_analytic ht hr.le hX n _ hcenter).differentiableAt
    (Projected.input_analytic ht hr.le hY n _ hcenter).differentiableAt
    hjet.1 hjet.2 ?_ ?_
  · filter_upwards [hnear] with z hz'
    rw [hmode.eqn z hz'.1, reflected_coefficient hr.le hR hz'.2 (-n), neg_neg]
  · filter_upwards [hnear, hsmall, hlocal] with z hz' hs he
    exact fourier_relation hs.2
      (modes_analytic_slice hG hs.1) (hG.per z hs.1)
      (modes_analytic_slice hX hs.1) (hX.per z hs.1)
      (modes_continuous_axis hr.le hR hz'.2)
      (modes_continuous_axis hr.le hY hs.1)
      he n

end Testing

end TwistBand
