-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.EnergyAbsorb

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem deriv_periodic_of_shift {f : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ x, f (x + period) = f x + a) :
    Function.Periodic (deriv f) period := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  intro x
  have ht : HasDerivAt (fun y : ℝ => y + period) 1 x :=
    (hasDerivAt_id x).add_const period
  have hleft : HasDerivAt (fun y => f (y + period))
      (deriv f (x + period) * 1) x :=
    (hd (x + period)).hasDerivAt.comp x ht
  have heq : (fun y => f (y + period)) = (fun y => f y + a) :=
    funext hs
  rw [mul_one, heq] at hleft
  exact hleft.unique ((hd x).hasDerivAt.add_const a)

private theorem ratio_periodic {γ V : ℝ → ℝ}
    (hp : PositiveSpeed V) (hc : ContDiff ℝ 1 γ)
    (hv : Lift V) (hg : Function.Periodic γ period) (h : ℝ) :
    Function.Periodic (ratio γ V h) period := by
  have hdV : Function.Periodic (deriv V) period :=
    deriv_periodic_of_shift (a := period) hp.1 hv
  have hdγ : Function.Periodic (deriv γ) period :=
    deriv_periodic_of_shift (a := 0) hc (fun x => by rw [hg x, add_zero])
  intro y
  have hsub : V (y + h) + period - (V y + period) = V (y + h) - V y := by
    ring
  unfold ratio v u Motion.slope speed
  rw [add_right_comm y period h, hv (y + h), hv y, hdV y,
    hg (V (y + h)), hg (V y), hdγ (V y), hsub]

private theorem ratio_eq_speed_cube_chord (γ V : ℝ → ℝ) (h y : ℝ) :
    ratio γ V h y = (speed V y)^3 * Energy.chord γ V h y := by
  simp only [ratio, v, u, Motion.slope, Energy.chord, div_pow, div_div_eq_mul_div]
  ring

private theorem continuous_chord_and_ratio {γ V : ℝ → ℝ} {h : ℝ}
    (hp : PositiveSpeed V) (hc : ContDiff ℝ 1 γ)
    (hu : ∀ y, u V h y ≠ 0) :
    Continuous (Energy.chord γ V h) ∧ Continuous (ratio γ V h) := by
  have hV : Continuous V := hp.1.continuous
  have hs : Continuous (speed V) := hp.1.continuous_deriv (by norm_num)
  have hdγ : Continuous (deriv γ) := hc.continuous_deriv (by norm_num)
  have ht : Continuous (fun y : ℝ => V (y + h)) :=
    hV.comp (continuous_id.add continuous_const)
  have hl : Continuous (fun y => V (y + h) - V y) := ht.sub hV
  have hn : ∀ y, V (y + h) - V y ≠ 0 := by
    intro y hy
    apply hu y
    simp [u, hy]
  have hch : Continuous (Energy.chord γ V h) := by
    exact (((hc.continuous.comp ht).sub (hc.continuous.comp hV)).sub
      (hl.mul (hdγ.comp hV))).div (hl.pow 2) (fun y => pow_ne_zero 2 (hn y))
  refine ⟨hch, ?_⟩
  have heq : ratio γ V h = fun y => (speed V y)^3 * Energy.chord γ V h y :=
    funext (ratio_eq_speed_cube_chord γ V h)
  rw [heq]
  exact (hs.pow 3).mul hch

private theorem secant_coefficient {m b h x : ℝ}
    (hm : 0 < m) (hb : m ≤ b) (hh : 0 < h)
    (hx : m * h ≤ |x|) (hs : 0 ≤ h * x) :
    2 * m^2 * h ≤ 2 * b * x := by
  have hx0 : 0 ≤ x := by
    by_contra! hneg
    exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg hh hneg)
  rw [abs_of_nonneg hx0] at hx
  have hb0 : 0 < b := hm.trans_le hb
  calc
    2 * m^2 * h = 2 * m * (m * h) := by ring
    _ ≤ 2 * b * x :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hx
        (by positivity) (by positivity)

private theorem chord_sq_bound {γ V : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hs : ∀ y, m ≤ speed V y) (h y : ℝ) :
    (Energy.chord γ V h y)^2 * m^6 ≤ (ratio γ V h y)^2 := by
  rw [ratio_eq_speed_cube_chord, mul_pow, ← pow_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hm.le (hs y) 6) (sq_nonneg _)

theorem chord_energy {γ V b : ℝ → ℝ} {α : ℝ} (hb : boundedSecants γ V b)
    (hr : riccati γ V b α) (hp : PositiveSpeed V) (hc : ContDiff ℝ 1 γ)
    (hv : Lift V) (hg : Function.Periodic γ period) :
    Energy.curvature γ V := by
  obtain ⟨m, M, hm, hM, hbounds, hsec⟩ := hb
  obtain ⟨K, r, c, hK, hr, hric⟩ := hr
  have hper : 0 < period := by
    unfold period
    positivity
  have hm' : 0 < 2 * m^2 := by positivity
  have hm6 : 0 < m^6 := by positivity
  have hs : ∀ y, m ≤ speed V y := fun y => (hbounds y).2.2.1
  refine ⟨(8 * period * (K + K^2 / (2 * m^2)) / (2 * m^2)) / m^6,
    by positivity, ?_⟩
  have hδ : 0 < min r ((m^2 / K)^2) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh'
  have hh : 0 < h := hh'.1
  have hle : h ≤ r ∧ h ≤ (m^2 / K)^2 :=
    le_min_iff.mp (le_of_lt hh'.2)
  have hsmall : K * Real.sqrt h ≤ (2 * m^2) / 2 := by
    have hsq : Real.sqrt h ≤ m^2 / K := by
      calc
        Real.sqrt h ≤ Real.sqrt ((m^2 / K)^2) := Real.sqrt_le_sqrt hle.2
        _ = m^2 / K := Real.sqrt_sq (by positivity)
    have hk := (le_div_iff₀ hK).mp hsq
    linarith
  have ha : |h| = h := abs_of_pos hh
  have hna : |-h| = h := by rw [abs_neg, ha]
  have hu : ∀ k : ℝ, |k| = h → ∀ y, m * h ≤ |u V k y| := by
    intro k hk y
    have ht := (hsec k y).1
    rw [hk] at ht
    exact ht
  have hcont : ∀ k : ℝ, |k| = h →
      Continuous (Energy.chord γ V k) ∧ Continuous (ratio γ V k) := by
    intro k hk
    apply continuous_chord_and_ratio hp hc
    intro y
    exact abs_pos.mp ((mul_pos hm hh).trans_le (hu k hk y))
  obtain ⟨hch, hd⟩ := hcont h ha
  obtain ⟨hchn, he⟩ := hcont (-h) hna
  have henergy :
      (∫ y in (0 : ℝ)..period,
        (ratio γ V h y)^2 + (ratio γ V (-h) y)^2) ≤
        8 * period * (K + K^2 / (2 * m^2)) / (2 * m^2) := by
    refine signed_energy (ratio γ V h) (ratio γ V (-h)) c α h (2 * m^2) K
      hd he (ratio_periodic hp hc hv hg h) (ratio_periodic hp hc hv hg (-h))
      hh hm' hK hsmall ?_ ?_
    · intro y
      have ht := hric h (by rw [ha]; exact hh) (by rw [ha]; exact hle.1) y
      rw [ha] at ht
      have hbpos := secant_coefficient hm (hbounds y).1 hh
        (hu h ha y) (hsec h y).2.2.2
      have hquad := mul_le_mul_of_nonneg_right hbpos
        (sq_nonneg (ratio γ V h y))
      linarith only [(abs_le.mp ht).2, hquad]
    · intro y
      have ht := hric (-h) (by rw [hna]; exact hh)
        (by rw [hna]; exact hle.1) y
      rw [hna] at ht
      have hsign : 0 ≤ h * (-u V (-h) y) := by
        rw [mul_neg, ← neg_mul]
        exact (hsec (-h) y).2.2.2
      have habs : m * h ≤ |-u V (-h) y| := by
        rw [abs_neg]
        exact hu (-h) hna y
      have hbneg := secant_coefficient hm (hbounds y).1 hh habs hsign
      have hquad := mul_le_mul_of_nonneg_right hbneg
        (sq_nonneg (ratio γ V (-h) y))
      linarith only [(abs_le.mp ht).1, hquad]
  have hci : Continuous (fun y =>
      ((Energy.chord γ V h y)^2 + (Energy.chord γ V (-h) y)^2) * m^6) :=
    ((hch.pow 2).add (hchn.pow 2)).mul continuous_const
  have hri : Continuous (fun y =>
      (ratio γ V h y)^2 + (ratio γ V (-h) y)^2) :=
    (hd.pow 2).add (he.pow 2)
  apply (le_div_iff₀ hm6).mpr
  rw [← intervalIntegral.integral_mul_const]
  refine le_trans ?_ henergy
  apply intervalIntegral.integral_mono_on hper.le
    (hci.intervalIntegrable _ _) (hri.intervalIntegrable _ _)
  intro y _
  rw [add_mul]
  exact add_le_add (chord_sq_bound (γ := γ) hm hs h y)
    (chord_sq_bound (γ := γ) hm hs (-h) y)

end TwistBand
