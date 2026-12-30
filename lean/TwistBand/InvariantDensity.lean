-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Cocycle
public import TwistBand.IrrationalShift
public import TwistBand.SpeedBound
public import TwistBand.Tangents

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma density_increment {g d : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (d x) x)
    {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ, g b - g a = d c * (b - a) := by
  have hdiff : Differentiable ℝ g := fun x => (hg x).differentiableAt
  obtain ⟨c, _, heq⟩ :=
    exists_deriv_eq_slope g hab hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [(hg c).deriv] at heq
  exact ⟨c, ((eq_div_iff (sub_pos.mpr hab).ne').mp heq).symm⟩

private lemma same_density_increments {u v d : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (d x) x)
    (hv : ∀ x, HasDerivAt v (d x) x)
    (x y : ℝ) :
    u x - u y = v x - v y := by
  let w : ℝ → ℝ := fun t => u t - v t
  have hw (t : ℝ) : HasDerivAt w 0 t := by
    have hsub := (hu t).sub (hv t)
    rw [sub_self] at hsub
    exact hsub
  have hlt (a b : ℝ) (hab : a < b) : w b = w a := by
    obtain ⟨c, heq⟩ :=
      density_increment (g := w) (d := fun _ => 0) hw hab
    exact sub_eq_zero.mp (heq.trans (zero_mul _))
  have heq : w x = w y := by
    rcases lt_trichotomy x y with h | h | h
    · exact (hlt x y h).symm
    · exact congrArg w h
    · exact hlt y x h
  change u x - v x = u y - v y at heq
  linarith

private lemma periodic_density_bounds {d : ℝ → ℝ}
    (hc : Continuous d) (hp : Function.Periodic d period)
    (hd : ∀ x, 0 < d x) (hper : 0 < period) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x, m ≤ d x ∧ d x ≤ M := by
  have hne : (Icc (0 : ℝ) period).Nonempty :=
    ⟨0, le_rfl, hper.le⟩
  obtain ⟨a, _, ha⟩ :=
    isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, _, hb⟩ :=
    isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨d a, d b, hd a, hd b, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hper).mp (Int.floor_le (x / period))
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hper).mp (Int.lt_floor_add_one (x / period))
  have hmem : x - (n : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor
    · exact sub_nonneg.mpr h₁
    · rw [add_mul, one_mul] at h₂
      linarith
  have hn : Function.Periodic d ((n : ℝ) * period) := by
    simpa only [zsmul_eq_mul] using hp.zsmul n
  have hval : d (x - (n : ℝ) * period) = d x := by
    have heq := hn (x - (n : ℝ) * period)
    rw [sub_add_cancel] at heq
    exact heq.symm
  rw [← hval]
  exact ⟨ha hmem, hb hmem⟩

private lemma bounded_slopes_of_periodic_derivative {H d : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x)
    (hc : Continuous d) (hp : Function.Periodic d period)
    (hd : ∀ x, 0 < d x) (hper : 0 < period) :
    BoundedSlopes H := by
  obtain ⟨m, M, hm, hM, hb⟩ :=
    periodic_density_bounds hc hp hd hper
  refine ⟨m, M, hm, hM, ?_⟩
  intro x y hxy
  rcases hxy.eq_or_lt with heq | hlt
  · subst y
    simp
  · obtain ⟨c, heq⟩ := density_increment hH hlt
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right (hb c).1 (sub_nonneg.mpr hlt.le),
      mul_le_mul_of_nonneg_right (hb c).2 (sub_nonneg.mpr hlt.le)⟩

theorem length_primitive {ρ f : ℝ → ℝ} (hc : Continuous ρ)
    (hp : Function.Periodic ρ period) (hpos : ∀ x, 0 < ρ x)
    (hf : ContDiff ℝ 1 f) (hd : ∀ x, ρ (f x) * deriv f x = ρ x) :
    ∃ H : ℝ → ℝ, Lift H ∧ PositiveSpeed H ∧ BoundedSlopes H ∧
      ∀ x y, H (f x) - H (f y) = H x - H y := by
  have hper : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, ρ t
  have hP (x : ℝ) : HasDerivAt P (ρ x) x := by
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  have hP0 : P 0 = 0 := by
    simp [P]
  have hPper : 0 < P period := by
    obtain ⟨c, heq⟩ := density_increment (g := P) (d := ρ) hP hper
    rw [hP0, sub_zero, sub_zero] at heq
    rw [heq]
    exact mul_pos (hpos c) hper
  let k : ℝ := period / P period
  have hk : 0 < k := div_pos hper hPper
  let H : ℝ → ℝ := fun x => k * P x
  have hH (x : ℝ) : HasDerivAt H (k * ρ x) x := by
    exact (hP x).const_mul k
  have hH0 : H 0 = 0 := by
    change k * P 0 = 0
    rw [hP0, mul_zero]
  have hHper : H period = period := by
    change period / P period * P period = period
    exact div_mul_cancel₀ _ hPper.ne'
  have hdc : Continuous (fun x => k * ρ x) :=
    continuous_const.mul hc
  have hdp : Function.Periodic (fun x => k * ρ x) period := by
    intro x
    change k * ρ (x + period) = k * ρ x
    rw [hp x]
  have hdpos (x : ℝ) : 0 < k * ρ x :=
    mul_pos hk (hpos x)
  have hderiv : deriv H = fun x => k * ρ x :=
    funext fun x => (hH x).deriv
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have hshift (x : ℝ) :
        HasDerivAt (fun t => H (t + period)) (k * ρ x) x := by
      have hadd : HasDerivAt (fun t : ℝ => t + period) 1 x :=
        (hasDerivAt_id' x).add_const period
      have hcomp : HasDerivAt (H ∘ (fun t : ℝ => t + period))
          (k * ρ (x + period) * 1) x :=
        (hH (x + period)).comp x hadd
      rw [hp x, mul_one] at hcomp
      exact hcomp
    intro y
    have heq := same_density_increments
      (u := fun t => H (t + period)) (v := H)
      (d := fun t => k * ρ t) hshift hH y 0
    change H (y + period) - H (0 + period) = H y - H 0 at heq
    rw [zero_add, hHper, hH0, sub_zero] at heq
    exact sub_eq_iff_eq_add.mp heq
  · constructor
    · apply contDiff_one_iff_deriv.mpr
      constructor
      · exact fun x => (hH x).differentiableAt
      · rw [hderiv]
        exact hdc
    · intro x
      rw [(hH x).deriv]
      exact hdpos x
  · exact bounded_slopes_of_periodic_derivative
      (H := H) (d := fun x => k * ρ x) hH hdc hdp hdpos hper
  · have hfd : Differentiable ℝ f := hf.differentiable (by simp)
    have hcomp (x : ℝ) :
        HasDerivAt (fun t => H (f t)) (k * ρ x) x := by
      have heq : HasDerivAt (H ∘ f)
          (k * ρ (f x) * deriv f x) x :=
        (hH (f x)).comp x (hfd x).hasDerivAt
      rw [mul_assoc, hd x] at heq
      exact heq
    exact same_density_increments
      (u := fun t => H (f t)) (v := H)
      (d := fun t => k * ρ t) hcomp hH

end TwistBand
