-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Kernel

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Kernel

private lemma displacement_quotient_limit {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (y a : ℝ) :
    Tendsto (fun s : ℝ => (u (y + s * a) - u y) / s)
      (𝓝[>] 0) (𝓝 (deriv u y * a)) := by
  have hi : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id _
  have ha : HasDerivAt (fun s : ℝ => y + s * a) a 0 := by
    simpa only [one_mul] using (hi.mul_const a).const_add y
  have hu' : HasDerivAt u (deriv u y) (y + 0 * a) := by
    simpa only [zero_mul, add_zero] using
      (hu.differentiable (by norm_num) y).hasDerivAt
  have hc : HasDerivAt (fun s : ℝ => u (y + s * a)) (deriv u y * a) 0 :=
    hu'.comp 0 ha
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
    apply nhdsWithin_mono
    intro t ht
    exact ne_of_gt (show 0 < t from ht)
  have hs : Tendsto
      (fun s : ℝ => slope (fun t : ℝ => u (y + t * a)) 0 s)
      (𝓝[>] 0) (𝓝 (deriv u y * a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hc).mono_left hright
  simpa only [slope_def_field, zero_mul, add_zero, sub_zero] using hs

private lemma quadratic_moment_bound {K u f : ℝ → ℝ} {L M : ℝ}
    (y : ℝ) (hl : boundedSpeed u L) (hM : 0 ≤ M)
    (hb : ∀ z : ℝ, |tangentError f (u y) z| ≤ M * (z - u y)^2)
    {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ‖K a * tangentError f (u y) (u (y + s * a)) / s^2‖ ≤
      |K a * a^2| * (M * L^2) := by
  have hw : |u (y + s * a) - u y| ≤ L * |s * a| := by
    have he : y + s * a - y = s * a := by ring
    simpa only [he] using hl.2 (y + s * a) y
  have hw2 : (u (y + s * a) - u y)^2 ≤ (L * |s * a|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs 2),
    div_le_iff₀ (pow_pos hs 2), abs_mul]
  calc
    _ ≤ |K a| * (M * (L * |s * a|)^2) :=
      mul_le_mul_of_nonneg_left
        ((hb (u (y + s * a))).trans (mul_le_mul_of_nonneg_left hw2 hM))
        (abs_nonneg _)
    _ = _ := by
      rw [mul_pow, sq_abs, abs_mul, abs_of_nonneg (sq_nonneg a)]
      ring

theorem quadratic_moment_limit {K u f : ℝ → ℝ} {L M : ℝ} (y : ℝ)
    (hk : Moments K) (hu : ContDiff ℝ 1 u) (hl : boundedSpeed u L)
    (hf : ContDiff ℝ 1 f) (hd : DifferentiableAt ℝ (deriv f) (u y))
    (hm : majorant f (u y) M)
    (hb : ∀ z : ℝ, |tangentError f (u y) z| ≤ M*(z-u y)^2)
    (ht : ∀ w : ℝ → ℝ, ∀ v : ℝ, Tendsto (fun s => w s / s) (𝓝[>] 0) (𝓝 v) →
      Tendsto (fun s => tangentError f (u y) (u y + w s) / s^2)
        (𝓝[>] 0) (𝓝 (deriv (deriv f) (u y) * v^2 / 2))) :
    Tendsto (fun s : ℝ => (∫ a, K a * tangentError f (u y) (u (y+s*a))) / s^2)
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun s a =>
    K a * tangentError f (u y) (u (y + s * a)) / s^2
  let C : ℝ := deriv (deriv f) (u y) * (deriv u y)^2 / 2
  let g : ℝ → ℝ := fun a => K a * a^2 * C
  let B : ℝ → ℝ := fun a => |K a * a^2| * (M * L^2)
  have hB : MeasureTheory.Integrable B := by
    simpa only [B, Real.norm_eq_abs] using
      hk.int2.norm.mul_const (M * L^2)
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F s) volume := by
    refine Eventually.of_forall fun s => ?_
    have harg : Continuous (fun a : ℝ => y + s * a) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hz : Continuous (fun a : ℝ => u (y + s * a)) :=
      hu.continuous.comp harg
    have herr : Continuous
        (fun a : ℝ => tangentError f (u y) (u (y + s * a))) :=
      ((hf.continuous.comp hz).sub continuous_const).sub
        (continuous_const.mul (hz.sub continuous_const))
    have hcont : Continuous (F s) :=
      (hk.cont.mul herr).div_const (s^2)
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ᵐ a : ℝ, ‖F s a‖ ≤ B a := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    exact Eventually.of_forall fun a =>
      quadratic_moment_bound (K := K) y hl hm.1 hb hs' a
  have hlim : ∀ᵐ a : ℝ,
      Tendsto (fun s => F s a) (𝓝[>] 0) (𝓝 (g a)) := by
    refine Eventually.of_forall fun a => ?_
    have hw := displacement_quotient_limit hu y a
    have ht' := ht (fun s => u (y + s * a) - u y) (deriv u y * a) hw
    have hcancel (z : ℝ) : u y + (z - u y) = z := by ring
    have hK : Tendsto (fun _ : ℝ => K a) (𝓝[>] 0) (𝓝 (K a)) :=
      tendsto_const_nhds
    have he : g a =
        K a * (deriv (deriv f) (u y) * (deriv u y * a)^2 / 2) := by
      dsimp only [g, C]
      ring
    rw [he]
    simpa only [F, hcancel, mul_div_assoc] using hK.mul ht'
  have hzero : (∫ a, g a) = 0 := by
    dsimp only [g]
    rw [integral_mul_const, hk.second, zero_mul]
  have hconv : Tendsto (fun s => ∫ a, F s a)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ a, g a)) :=
    tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB hlim
  rw [hzero] at hconv
  simpa only [F, div_eq_mul_inv, integral_mul_const] using hconv

end TwistBand
