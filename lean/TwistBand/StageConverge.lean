-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Loop
public import TwistBand.NearGrowth
public import TwistBand.FixedSeries
public import TwistBand.UniformRemainder
public import TwistBand.LimitPassing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division
theorem fixed_convergence {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {α M s D A δ eps0 : ℝ} {u : ℝ → ℝ} {V X Y : ℕ → Fn}
    (h : Generating F U Ω L) (hM : 1 ≤ M) (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 1 ≤ D) (ha : 1 ≤ A) (he : 0 < eps0)
    (hsmall : StepSchedule.Smallness D A eps0 1) (ht : 2*(D*eps0) < δ/2)
    (hstable : stable L Ω α u M δ) (hnear : Fixed.near u s (δ/2) (V 0))
    (hp : ∀ j, Fixed.Pair L α (radius s j) s (StepSchedule.envelope A eps0 j) (V j) (X j) (Y j))
    (hc : ∀ j, Changes (radius s (j+1)) s (StepSchedule.envelope A eps0 j) (D*A^j) (V j) (V (j+1))) :
    ∃ W : Fn, LiftOn (s/4) W ∧ Bounds L Ω α (s/4) M W ∧ ∀ x : ℝ, euler L W α x = 0 := by
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one ha
  have hD : 0 ≤ D := le_trans zero_le_one hd
  have hr : 0 < s/2 := half_pos hs
  have hrs : s/2 ≤ s := by linarith only [hs]
  have hr1 : s/2 ≤ 1 := hrs.trans hs1
  have hrad (j : ℕ) : s/2 ≤ radius s j := by
    unfold Fixed.radius
    exact le_add_of_nonneg_right (by positivity)
  have hsub {r : ℝ} (hle : s/2 ≤ r) : strip (s/2) ⊆ strip r := by
    intro z hz
    change |z.im| ≤ s/2 at hz
    exact hz.trans hle
  have henv (j : ℕ) : 0 < StepSchedule.envelope A eps0 j := by
    unfold StepSchedule.envelope
    positivity
  have hp' (j : ℕ) :
      Fixed.Pair L α (s/2) s (StepSchedule.envelope A eps0 j) (V j) (X j) (Y j) :=
    pair_enlarge (hp j) (hrad j) hs (henv j).le le_rfl
  have hval : ∀ j, ∀ z ∈ strip (s/2),
      ‖V (j+1) z - V j z‖ ≤ StepSchedule.budget D eps0 j := by
    intro j z hz
    have hk : 0 ≤ D*A^j := mul_nonneg hD (pow_nonneg hA.le j)
    calc
      ‖V (j+1) z - V j z‖ ≤ D*A^j*s*StepSchedule.envelope A eps0 j :=
        (hc j).value z (hsub (hrad (j+1)) hz)
      _ ≤ D*A^j*StepSchedule.envelope A eps0 j :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk hs1) (henv j).le
      _ = StepSchedule.budget D eps0 j :=
        StepSchedule.weighted_envelope D A eps0 hA j
  have hslope : ∀ j, ∀ z ∈ strip (s/2),
      ‖deriv (V (j+1)) z - deriv (V j) z‖ ≤ StepSchedule.budget D eps0 j := by
    intro j z hz
    rw [← StepSchedule.weighted_envelope D A eps0 hA j]
    exact (hc j).slope z (hsub (hrad (j+1)) hz)
  have hinit : Fixed.near u (s/2) (δ/2) (V 0) := by
    intro z hz
    exact hnear z (hsub hrs hz)
  obtain ⟨W, hW, hn, hlim⟩ :=
    iterate_uniform hr V D A eps0 1 hsmall (fun j => (hp' j).lift)
      hval hslope u (δ/2) hinit
  have htotal : δ/2 + 2*(D*eps0) ≤ δ := by
    linarith only [ht]
  have hn' : Fixed.near u (s/2/2) δ W := by
    intro z hz
    exact ⟨(hn z hz).1.trans htotal, (hn z hz).2.trans htotal⟩
  have hb := hstable (s/2/2) W hn'
  have hres : ∀ x : ℝ, Tendsto (fun j => euler L (V j) α x) atTop (𝓝 0) := by
    intro x
    have hdecay : Tendsto
        (fun j => (20*s^2+10*s^3)/(s/2) * StepSchedule.envelope A eps0 j)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (StepSchedule.envelope_tendsto_zero hsmall.growth eps0).const_mul
          ((20*s^2+10*s^3)/(s/2))
    exact squeeze_zero_norm
      (fun j => residual_on_axis hr hr1 hs (henv j) (hp' j) x) hdecay
  rw [show s/4 = s/2/2 by ring]
  exact ⟨W, hW, hb, pass_stationary (V := V) h (half_pos hr) hM hb hlim hres⟩

end TwistBand
