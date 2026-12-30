-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Kernel

private def momentTransform (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ a : ℝ, Complex.ofReal (f a) * wave t a

private lemma momentTransform_zero (f : ℝ → ℝ) :
    momentTransform f 0 = Complex.ofReal (∫ a, f a) := by
  simp only [momentTransform, wave, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]
  exact integral_ofReal

private lemma norm_wave_real (t a : ℝ) :
    ‖wave t a‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma hasDerivAt_weighted_wave (b a t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.ofReal b * wave u a)
      (Complex.I * (Complex.ofReal (b * a) * wave t a)) t := by
  have hcast : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simp at h
    exact h
  simpa only [wave, Complex.ofReal_mul, mul_one, one_mul, mul_assoc,
    mul_left_comm, mul_comm] using
    ((((hcast.const_mul Complex.I).mul_const (a : ℂ)).cexp).const_mul (b : ℂ))

private lemma hasDerivAt_momentTransform (f : ℝ → ℝ) (hc : Continuous f)
    (hi : MeasureTheory.Integrable f)
    (hi1 : MeasureTheory.Integrable (fun a => f a * a)) (t : ℝ) :
    HasDerivAt (momentTransform f)
      (Complex.I * momentTransform (fun a => f a * a) t) t := by
  let F : ℝ → ℝ → ℂ := fun u a => Complex.ofReal (f a) * wave u a
  let D : ℝ → ℝ → ℂ := fun u a =>
    Complex.I * (Complex.ofReal (f a * a) * wave u a)
  have hF (u : ℝ) : Continuous (F u) := by
    unfold F wave
    fun_prop
  have hD (u : ℝ) : Continuous (D u) := by
    unfold D wave
    fun_prop
  have hFi : MeasureTheory.Integrable (F t) := by
    refine hi.norm.mono' (hF t).aestronglyMeasurable ?_
    refine Eventually.of_forall fun a => ?_
    simp [F, norm_mul, norm_wave_real]
  have hb : ∀ᵐ a : ℝ ∂volume, ∀ u ∈ (Set.univ : Set ℝ),
      ‖D u a‖ ≤ ‖f a * a‖ := by
    refine Eventually.of_forall fun a u _ => ?_
    simp [D, norm_mul, norm_wave_real]
  have hd : ∀ᵐ a : ℝ ∂volume, ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun v => F v a) (D u a) u := by
    exact Eventually.of_forall fun a u _ => hasDerivAt_weighted_wave (f a) a u
  have hder : HasDerivAt (fun u => ∫ a, F u a) (∫ a, D t a) t := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun a => ‖f a * a‖)
      (s := Set.univ) (μ := volume)
      univ_mem
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
      hFi (hD t).aestronglyMeasurable hb hi1.norm hd).2
  have he : (∫ a, D t a) =
      Complex.I * momentTransform (fun a => f a * a) t := by
    unfold D momentTransform
    rw [integral_const_mul]
  rw [he] at hder
  exact hder

private lemma next_momentTransform_zero (f : ℝ → ℝ) (hc : Continuous f)
    (hi : MeasureTheory.Integrable f)
    (hi1 : MeasureTheory.Integrable (fun a => f a * a))
    (c : ℂ)
    (h : ∀ t : ℝ, |t| < 1/2 → momentTransform f t = c) :
    ∀ t : ℝ, |t| < 1/2 →
      momentTransform (fun a => f a * a) t = 0 := by
  intro t ht
  have hopen : IsOpen {u : ℝ | |u| < 1/2} :=
    isOpen_lt continuous_id.abs continuous_const
  have heq : momentTransform f =ᶠ[𝓝 t] fun _ => c := by
    filter_upwards [hopen.mem_nhds ht] with u hu
    exact h u hu
  have hzero : HasDerivAt (momentTransform f) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq heq
  have he : Complex.I * momentTransform (fun a => f a * a) t = 0 :=
    (hasDerivAt_momentTransform f hc hi hi1 t).unique hzero
  exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero

theorem moments_of_transform (g : ℝ → ℝ) (hg : Continuous g)
    (hint : ∀ j : ℕ, MeasureTheory.Integrable (fun a => |g a| * |a|^j))
    (hf : ∀ t : ℝ, |t| ≤ 1/2 →
      (∫ a : ℝ, Complex.ofReal (g a) * wave t a) = 1) : Moments g := by
  have hi (j : ℕ) :
      MeasureTheory.Integrable (fun a => g a * a ^ j) := by
    have hc : Continuous (fun a : ℝ => g a * a ^ j) := by
      fun_prop
    refine (hint j).mono' hc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun a => ?_
    simp [Real.norm_eq_abs, abs_mul, abs_pow]
  have hi0 : MeasureTheory.Integrable g := by
    simpa using hi 0
  have hi1 : MeasureTheory.Integrable (fun a => g a * a) := by
    simpa using hi 1
  have hi2 : MeasureTheory.Integrable (fun a => g a * a * a) := by
    simpa only [pow_two, mul_assoc] using hi 2
  have hc1 : Continuous (fun a : ℝ => g a * a) := by
    fun_prop
  have hflat : ∀ t : ℝ, |t| < 1/2 → momentTransform g t = 1 :=
    fun t ht => hf t ht.le
  have hfirst := next_momentTransform_zero g hg hi0 hi1 1 hflat
  have hsecond := next_momentTransform_zero
    (fun a => g a * a) hc1 hi1 hi2 0 hfirst
  have hz : |(0 : ℝ)| < 1/2 := by norm_num
  refine ⟨hg, hi0, hi1, hi 2, ?_, ?_, ?_⟩
  · simpa only [momentTransform_zero, Complex.ofReal_re, Complex.one_re] using
      congrArg Complex.re (hflat 0 hz)
  · simpa only [momentTransform_zero, Complex.ofReal_re, Complex.zero_re] using
      congrArg Complex.re (hfirst 0 hz)
  · simpa only [momentTransform_zero, Complex.ofReal_re, Complex.zero_re,
      pow_two, mul_assoc] using congrArg Complex.re (hsecond 0 hz)

end TwistBand
