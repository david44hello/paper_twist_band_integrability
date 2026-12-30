-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Kernel Row
open scoped ComplexConjugate

private lemma lift_wave_conj (t : ℝ) (z : ℂ) :
    conj (wave t z) = wave (-t) (conj z) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

private lemma lift_symbol_even {χ K g} (h : KernelData χ K g) (t : ℝ) :
    χ (-t) = χ t := by
  have hzero (v : ℝ) :
      (∫ a : ℝ, K 0 a * wave v a) = (χ v : ℂ) := by
    simpa using h.transform 0 v
  apply Complex.ofReal_injective
  calc
    (χ (-t) : ℂ) = ∫ a : ℝ, K 0 a * wave (-t) a := (hzero (-t)).symm
    _ = ∫ a : ℝ, conj (K 0 a * wave t a) := by
      simp only [map_mul, h.axis, Complex.conj_ofReal, lift_wave_conj]
    _ = conj (∫ a : ℝ, K 0 a * wave t a) := by
      rw [integral_conj]
    _ = (χ t : ℂ) := by
      rw [hzero, Complex.conj_ofReal]

private lemma lift_coefficient_conj (f : ℝ → ℝ) (n : ℤ) :
    conj (coefficient (fun y => Complex.ofReal (f y)) n) =
      coefficient (fun y => Complex.ofReal (f y)) (-n) := by
  have hp : (0 : ℝ) ≤ period := by
    unfold period
    positivity
  unfold coefficient
  rw [map_div₀, Complex.conj_ofReal,
    intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp,
    ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal, lift_wave_conj, Int.cast_neg, neg_neg]

private lemma lift_neg_mem_supported {s : ℝ} {n : ℤ} (hn : n ∈ supported s) :
    -n ∈ supported s := by
  simp only [supported, Finset.mem_Icc] at hn ⊢
  omega

private lemma lift_filterPoly_conj {χ K g} (h : KernelData χ K g)
    (s : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    filterPoly χ s f (conj z) = conj (filterPoly χ s f z) := by
  classical
  unfold filterPoly
  rw [map_sum]
  refine Finset.sum_bij (fun n _ => -n)
    (fun n hn => lift_neg_mem_supported hn) ?_ ?_ ?_
  · intro n _ m _ hnm
    exact neg_inj.mp hnm
  · intro n hn
    exact ⟨-n, lift_neg_mem_supported hn, neg_neg n⟩
  · intro n _
    simp only [map_mul, lift_coefficient_conj, Complex.conj_ofReal,
      lift_wave_conj, Int.cast_neg, neg_neg, mul_neg, lift_symbol_even h]

private lemma lift_supported_bound {s : ℝ} (hs : 0 < s)
    (n : ℤ) (hn : n ∈ supported s) :
    |(n : ℝ)| * s ≤ 1 := by
  simp only [supported, Finset.mem_Icc] at hn
  have habs : |(n : ℝ)| ≤ ((⌊s⁻¹⌋ : ℤ) : ℝ) := by
    rw [abs_le]
    constructor
    · exact_mod_cast hn.1
    · exact_mod_cast hn.2
  calc
    |(n : ℝ)| * s ≤ s⁻¹ * s :=
      mul_le_mul_of_nonneg_right (habs.trans (Int.floor_le _)) hs.le
    _ = 1 := inv_mul_cancel₀ hs.ne'

private lemma lift_input_bounded {f : ℝ → ℝ} (hf : admissibleInput f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hc : IsCompact (Set.Icc (0 : ℝ) period) := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.1.continuousOn
  refine ⟨C, fun x => ?_⟩
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hn' : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  have heq : f (x - (n : ℝ) * period) = f x := by
    simpa only [zsmul_eq_mul, Int.cast_neg, neg_mul, sub_eq_add_neg] using
      (hf.2.zsmul (-n) x)
  rw [← heq]
  apply hC
  constructor
  · exact sub_nonneg.mpr hn
  · linarith

private lemma lift_input_integrable {g f : ℝ → ℝ}
    (hg : Moments g) (hf : admissibleInput f) (s y : ℝ) :
    MeasureTheory.Integrable (fun a : ℝ => g a * f (y + s * a)) := by
  obtain ⟨C, hC⟩ := lift_input_bounded hf
  have ha : Continuous (fun a : ℝ => y + s * a) := by
    fun_prop
  have hc : Continuous (fun a : ℝ => g a * f (y + s * a)) :=
    hg.cont.mul (hf.1.comp ha)
  refine (hg.int0.norm.mul_const C).mono' hc.aestronglyMeasurable ?_
  filter_upwards with a
  simpa only [norm_mul] using
    mul_le_mul_of_nonneg_left (hC (y + s * a)) (norm_nonneg (g a))

private lemma lift_smooth_affine {g u : ℝ → ℝ}
    (hg : Moments g) (hf : admissibleInput (fun x => u x - x)) (s y : ℝ) :
    smooth g u s y = y + smooth g (fun x => u x - x) s y := by
  have h₁ : MeasureTheory.Integrable
      (fun a : ℝ => g a * y + g a * a * s) :=
    (hg.int0.mul_const y).add (hg.int1.mul_const s)
  have h₂ : MeasureTheory.Integrable
      (fun a : ℝ => g a * (u (y + s * a) - (y + s * a))) :=
    lift_input_integrable hg hf s y
  unfold smooth
  calc
    (∫ a : ℝ, g a * u (y + s * a)) =
        ∫ a : ℝ, (g a * y + g a * a * s) +
          g a * (u (y + s * a) - (y + s * a)) := by
      apply integral_congr_ae
      filter_upwards with a
      ring
    _ = y + ∫ a : ℝ, g a * (u (y + s * a) - (y + s * a)) := by
      rw [integral_add h₁ h₂,
        integral_add (hg.int0.mul_const y) (hg.int1.mul_const s)]
      simp only [integral_mul_const, hg.mass, hg.first, one_mul, zero_mul, add_zero]

private lemma lift_convolve_axis {χ K g} (h : KernelData χ K g)
    (s : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    convolve K s f (y : ℂ) = Complex.ofReal (smooth g f s y) := by
  simp only [convolve, Complex.ofReal_im, zero_div, h.axis,
    Complex.ofReal_re, ← Complex.ofReal_mul, smooth]
  first
  | apply MeasureTheory.integral_ofReal
  | exact Complex.ofRealLI.integral_comp_comm (fun a : ℝ => g a * f (y + s * a))
  | apply MeasureTheory.integral_complex_ofReal

theorem lift_convolution {χ K g} (h : KernelData χ K g) (law : FourierLaw χ K)
    {u : ℝ → ℝ} (hu : Continuous u) (hl : Lift u) {s : ℝ} (hs : 0 < s) :
    let V := fun z => z + convolve K s (fun x => u x - x) z
    CutoffLift s V ∧ trace V = smooth g u s := by
  dsimp only
  have hf : admissibleInput (fun x => u x - x) := by
    refine ⟨hu.sub continuous_id, ?_⟩
    intro x
    change u (x + period) - (x + period) = u x - x
    rw [hl x]
    ring
  constructor
  · rw [law s hs _ hf]
    constructor
    · intro z
      simp only [map_add, lift_filterPoly_conj h]
    · refine ⟨supported s,
        fun n => coefficient (fun y => Complex.ofReal (u y - y)) n *
          Complex.ofReal (χ (s * (n : ℝ))),
        lift_supported_bound hs, ?_⟩
      intro y
      simp [filterPoly, wave]
  · funext y
    change ((y : ℂ) + convolve K s (fun x => u x - x) (y : ℂ)).re =
      smooth g u s y
    rw [lift_convolve_axis h, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    exact (lift_smooth_affine h.moments hf s y).symm

end TwistBand
