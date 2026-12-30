-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Energy
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Energy

private theorem continuous_chord {γ V : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hV : Continuous V) (hi : StrictMono V) {h : ℝ} (hh : h ≠ 0) :
    Continuous (chord γ V h) := by
  have hne (y : ℝ) : V (y + h) - V y ≠ 0 := by
    intro hz
    have heq : y + h = y := hi.injective (sub_eq_zero.mp hz)
    exact hh (by linarith)
  have hd : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hs : Continuous (fun y : ℝ => V (y + h)) :=
    hV.comp (show Continuous (fun y : ℝ => y + h) by fun_prop)
  have hl : Continuous (fun y : ℝ => V (y + h) - V y) := hs.sub hV
  exact (((hγ.continuous.comp hs).sub (hγ.continuous.comp hV)).sub
    (hl.mul (hd.comp hV))).div (hl.pow 2)
      (fun y => pow_ne_zero 2 (hne y))

private theorem periodic_chord {γ V : ℝ → ℝ}
    (hp : Function.Periodic γ period) (hv : Lift V) (h : ℝ) :
    Function.Periodic (chord γ V h) period := by
  have hd : Function.Periodic (deriv γ) period := by
    intro x
    have he : (fun t => γ (t + period)) = γ := funext hp
    calc
      deriv γ (x + period) = deriv (fun t => γ (t + period)) x := by
        rw [deriv_comp_add_const]
      _ = deriv γ x := by rw [he]
  intro y
  have hs : y + period + h = y + h + period := by ring
  have hl : V (y + h) + period - (V y + period) = V (y + h) - V y := by
    ring
  simp only [chord, hs, hv (y + h), hv y, hp (V (y + h)), hp (V y),
    hd (V y), hl]

private theorem chord_algebra (x y a b p q h : ℝ)
    (hl : 0 < y - x) (hh : 0 < h) :
    (q - p) / h = ((y - x) / h) *
      ((b - a - (y - x) * p) / (y - x)^2 +
       (a - b - (x - y) * q) / (x - y)^2) := by
  rw [show x - y = -(y - x) by ring, neg_sq]
  field_simp [hl.ne', hh.ne'] <;> ring

private theorem square_mul_add_bound {r M : ℝ} (hr : 0 ≤ r) (hrM : r ≤ M)
    (a b : ℝ) :
    (r * (a + b))^2 ≤ 2 * M^2 * (a^2 + b^2) := by
  have hr2 : r^2 ≤ M^2 := by nlinarith
  have hab : (a + b)^2 ≤ 2 * (a^2 + b^2) := by
    nlinarith [sq_nonneg (a - b)]
  calc
    (r * (a + b))^2 = r^2 * (a + b)^2 := mul_pow _ _ _
    _ ≤ M^2 * (a + b)^2 :=
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ ≤ M^2 * (2 * (a^2 + b^2)) :=
      mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    _ = 2 * M^2 * (a^2 + b^2) := by ring

private theorem quotient_sq_le_chords {γ V : ℝ → ℝ} {M : ℝ}
    (hi : StrictMono V)
    (hs : ∀ x y : ℝ, x ≤ y → V y - V x ≤ M * (y - x))
    {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (quotient (deriv γ ∘ V) h y)^2 ≤
      2 * M^2 * ((chord γ V h y)^2 + (chord γ V (-h) (y + h))^2) := by
  have hy : y < y + h := by linarith
  have hl : 0 < V (y + h) - V y := sub_pos.mpr (hi hy)
  have hr : 0 ≤ (V (y + h) - V y) / h := div_nonneg hl.le hh.le
  have hrM : (V (y + h) - V y) / h ≤ M := by
    apply (div_le_iff₀ hh).mpr
    simpa only [show y + h - y = h by ring] using hs y (y + h) hy.le
  have he : quotient (deriv γ ∘ V) h y =
      ((V (y + h) - V y) / h) *
        (chord γ V h y + chord γ V (-h) (y + h)) := by
    simp only [quotient, Function.comp_apply, chord,
      show y + h + -h = y by ring]
    exact chord_algebra (V y) (V (y + h)) (γ (V y)) (γ (V (y + h)))
      (deriv γ (V y)) (deriv γ (V (y + h))) h hl hh
  rw [he]
  exact square_mul_add_bound hr hrM _ _

private theorem integral_periodic_shift {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f period) (h : ℝ) :
    (∫ y in (0 : ℝ)..period, f (y + h)) =
      ∫ y in (0 : ℝ)..period, f y := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable a b
  have he : (fun y => f (y + period)) = f := funext hp
  have hper : (∫ y in period..period + h, f y) =
      ∫ y in (0 : ℝ)..h, f y := by
    calc
      (∫ y in period..period + h, f y) =
          ∫ y in (0 : ℝ)..h, f (y + period) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm h period]
      _ = ∫ y in (0 : ℝ)..h, f y := by rw [he]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 period) (hi period (period + h))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 h) (hi h (period + h))
  rw [hper] at h₁
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  linarith

private theorem integral_shift_bound {f g q : ℝ → ℝ} {h K : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hq : Continuous q)
    (hp : Function.Periodic g period)
    (hle : ∀ y, q y ≤ K * (f y + g (y + h))) :
    (∫ y in (0 : ℝ)..period, q y) ≤
      K * (∫ y in (0 : ℝ)..period, f y + g y) := by
  have hper : (0 : ℝ) ≤ period := by
    unfold period
    positivity
  have hg' : Continuous (fun y : ℝ => g (y + h)) :=
    hg.comp (show Continuous (fun y : ℝ => y + h) by fun_prop)
  have hright : Continuous (fun y : ℝ => K * (f y + g (y + h))) :=
    continuous_const.mul (hf.add hg')
  calc
    (∫ y in (0 : ℝ)..period, q y) ≤
        ∫ y in (0 : ℝ)..period, K * (f y + g (y + h)) := by
      apply intervalIntegral.integral_mono_on hper
        (hq.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
      intro y _
      exact hle y
    _ = K * (∫ y in (0 : ℝ)..period, f y + g y) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hf.intervalIntegrable _ _)
          (hg'.intervalIntegrable _ _),
        integral_periodic_shift hg hp h,
        intervalIntegral.integral_add (hf.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)]

theorem energy_of_chords {γ V : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hp : Function.Periodic γ period) (hv : Lift V) (hb : BoundedSlopes V)
    (hc : curvature γ V) : bounded (deriv γ ∘ V) := by
  obtain ⟨e, he, hmono, _, _⟩ := slope_lift_homeomorph hb hv
  have hV : Continuous V := by
    rw [← he]
    exact e.continuous
  have hi : StrictMono V := by
    rw [← he]
    exact hmono
  obtain ⟨m, M, _, hM, hs⟩ := hb
  obtain ⟨C, hC, hcurv⟩ := hc
  refine ⟨2 * M^2 * C, by positivity, ?_⟩
  filter_upwards [hcurv, self_mem_nhdsWithin] with h hbound hh
  change 0 < h at hh
  have hd : Continuous (deriv γ ∘ V) :=
    (hγ.continuous_deriv (by simp)).comp hV
  have hq : Continuous (quotient (deriv γ ∘ V) h) := by
    unfold quotient
    exact ((hd.comp (show Continuous (fun y : ℝ => y + h) by fun_prop)).sub
      hd).div_const h
  have hf : Continuous (fun y => (chord γ V h y)^2) :=
    (continuous_chord hγ hV hi hh.ne').pow 2
  have hg : Continuous (fun y => (chord γ V (-h) y)^2) :=
    (continuous_chord hγ hV hi (neg_ne_zero.mpr hh.ne')).pow 2
  have hgp : Function.Periodic (fun y => (chord γ V (-h) y)^2) period := by
    intro y
    exact congrArg (fun t : ℝ => t^2) (periodic_chord hp hv (-h) y)
  have hu : ∀ x y : ℝ, x ≤ y → V y - V x ≤ M * (y - x) :=
    fun x y hxy => (hs x y hxy).2
  calc
    (∫ y in (0 : ℝ)..period, (quotient (deriv γ ∘ V) h y)^2) ≤
        2 * M^2 * (∫ y in (0 : ℝ)..period,
          (chord γ V h y)^2 + (chord γ V (-h) y)^2) :=
      integral_shift_bound (h := h) (K := 2 * M^2) hf hg (hq.pow 2) hgp
        (fun y => quotient_sq_le_chords hi hu hh y)
    _ ≤ 2 * M^2 * C :=
      mul_le_mul_of_nonneg_left hbound (by positivity)

end TwistBand
