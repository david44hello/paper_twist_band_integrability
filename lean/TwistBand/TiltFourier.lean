-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma raw_coeff_differentiable (hr : 0 < r) (hd : 0 < d)
    (h : Joint.Field a r d H) (n : ℤ) :
    DifferentiableAt ℂ (coeffs H n) (a : ℂ) := by
  refine (Jet.coeff_derivative (G := H) (n := n) (t := (a : ℂ)) hd ?_).differentiableAt
  intro y z hz
  apply h.analytic (y, z)
  constructor
  · simpa using hr.le
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hz

private lemma raw_slice_analytic (h : Joint.Field a r d H)
    (ht : ‖t - (a : ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt H t) (strip r) := by
  intro y hy
  let ι : ℂ → ComplexPlane := fun u => (u, t)
  have hp : AnalyticAt ℂ ι y := by
    unfold ι
    first
    | fun_prop
    | exact analyticAt_id.prodMk analyticAt_const
    | exact analyticAt_id.prod analyticAt_const
  have hh : AnalyticAt ℂ (Function.uncurry H) (ι y) :=
    h.analytic (y, t) ⟨hy, ht⟩
  exact hh.comp hp

private lemma raw_coefficient_neg (f : ℝ → ℂ) (n : ℤ) :
    coefficient (fun y => -f y) n = -coefficient f n := by
  simp only [coefficient, neg_mul, intervalIntegral.integral_neg, neg_div]

private lemma use_fourier_identity {u v : ℂ} {P : Prop}
    (h : u = v) (f : u = v → P) : P :=
  f h

private lemma raw_fourier_identity {H X Y E : Fn}
    (hr : 0 < r) (ht : |t.im| < r)
    (hH : AnalyticOnNhd ℂ H (strip r))
    (hpH : Function.Periodic H (period : ℂ))
    (hX : AnalyticOnNhd ℂ X (strip r))
    (hpX : Function.Periodic X (period : ℂ))
    (hY : AnalyticOnNhd ℂ Y (strip r))
    (he : ∀ y : ℝ, E y = backward (X - H) t y + Y y)
    (n : ℤ) :
    Testing.m n t * (coefficient (fun y => H y) n - 0) =
      Testing.m n t * coefficient (fun y => X y) n +
        coefficient (fun y => Y y) n + 0 - coefficient (fun y => E y) n := by
  have hG : AnalyticOnNhd ℂ (-H) (strip r) := by
    intro y hy
    exact (hH y hy).neg
  have hpG : Function.Periodic (-H) (period : ℂ) := by
    intro y
    exact congrArg (fun u : ℂ => -u) (hpH y)
  have hcY : Continuous (fun y : ℝ => Y y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hy : (y : ℂ) ∈ strip r := by
      simpa [strip] using hr.le
    exact (hY (y : ℂ) hy).continuousAt.comp
      (x := y) Complex.continuous_ofReal.continuousAt
  have hcR : Continuous (fun _ : ℝ => (0 : ℂ)) := continuous_const
  have ht' : |t.im| ≤ r := ht.le
  have hneg := raw_coefficient_neg (fun y : ℝ => H y) n
  have hzero : coefficient (fun _ : ℝ => (0 : ℂ)) n = 0 := by
    simp [coefficient]
  apply use_fourier_identity
  · apply Testing.fourier_relation (r := r) (t := t) (n := n)
      (G := fun y _ => -H y) (R := fun _ _ => 0)
      (X := fun y _ => X y) (Y := fun y _ => Y y)
      (E := fun y _ => E y)
    all_goals
      first
      | assumption
      | exact hG
      | exact hpG
      | exact hX
      | exact hpX
      | exact hY
      | exact hcY
      | exact hcR
      | exact ⟨hG, hpG⟩
      | exact ⟨hX, hpX⟩
      | exact continuous_const
      | exact fun _ _ => analyticAt_const
      | exact fun _ => rfl
      | intro y
        simp [he, sectionAt, backward] <;> ring
  · intro h
    simp only [coeffs, sectionAt, Pi.neg_apply, Pi.zero_apply,
      hneg, hzero, Testing.m] at h ⊢
    rw [h]
    ring

theorem raw_equations {X Y E : Trial}
    (hr : 0 < r) (hd : 0 < d)
    (hu : Joint.Field a r d H) (hx : Joint.Field a r d X) (hy : Joint.Field a r d Y)
    (hz : ∀ x : ℝ, E x a = 0)
    (hj : ∀ k : ℤ, wave k a = 1 → HasDerivAt (coeffs E k) 0 (a:ℂ))
    (he : ∀ᶠ z in 𝓝 (a:ℂ), ∀ y : ℝ,
      E y z = backward (sectionAt X z - sectionAt H z) z y + Y y z)
    (n : ℤ) :
    Testing.Equations a n 0 (coeffs H n) (fun _ => 0) (coeffs X n) (coeffs Y n) (coeffs E n) := by
  refine ⟨raw_coeff_differentiable hr hd hu n, differentiableAt_const _,
    raw_coeff_differentiable hr hd hx n, raw_coeff_differentiable hr hd hy n,
    ?_, ?_, ?_⟩
  · simp [coeffs, coefficient, hz]
  · intro hm
    first
    | exact (Testing.root_compatible (V := E) (a := a) (n := n) hz hj).2 hm
    | apply hj n
      unfold Testing.m wave at hm
      rw [mul_neg, Complex.exp_neg] at hm
      have hi := congrArg (fun u : ℂ => u⁻¹) (sub_eq_zero.mp hm)
      simpa [wave] using hi.symm
  · filter_upwards [he, Metric.ball_mem_nhds (a : ℂ) (lt_min hr hd)] with z hez hzb
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hzb
    have hzd : ‖z - (a : ℂ)‖ ≤ d := hzb.2.le
    have hzi : |z.im| < r := by
      have hi := (Complex.abs_im_le_norm (z - (a : ℂ))).trans_lt hzb.1
      simpa using hi
    exact raw_fourier_identity (H := sectionAt H z) (X := sectionAt X z)
      (Y := sectionAt Y z) (E := sectionAt E z) hr hzi
      (raw_slice_analytic hu hzd) (hu.per z hzd)
      (raw_slice_analytic hx hzd) (hx.per z hzd)
      (raw_slice_analytic hy hzd) hez n

end Tilt

end TwistBand
