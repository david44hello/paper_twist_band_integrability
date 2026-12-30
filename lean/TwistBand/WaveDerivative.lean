-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Bandlimit

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff Kernel

private lemma reduce_to_period {f : ℝ → ℝ} (hf : admissibleInput f)
    (x : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) period, ∀ t : ℝ, f (x + t) = f (r + t) := by
  have hp : 0 < period := by
    unfold period
    positivity
  let n : ℤ := ⌊x / period⌋
  have hlo : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / period))
  have hhi : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / period))
  refine ⟨x - n • period, ?_, ?_⟩
  · rw [zsmul_eq_mul]
    constructor <;> linarith
  · intro t
    rw [show x + t = (x - n • period + t) + n • period by ring]
    exact (hf.2.zsmul n) _

private lemma admissible_bound {f : ℝ → ℝ} (hf : admissibleInput f) :
    ∃ B : ℝ, ∀ x : ℝ, |f x| ≤ B := by
  have hp : 0 ≤ period := by
    unfold period
    positivity
  have hn : (Icc (0 : ℝ) period).Nonempty := ⟨0, le_rfl, hp⟩
  obtain ⟨y, _, hy⟩ :=
    isCompact_Icc.exists_isMaxOn hn hf.1.abs.continuousOn
  refine ⟨|f y|, ?_⟩
  intro x
  obtain ⟨r, hr, heq⟩ := reduce_to_period hf x
  have hx : f x = f r := by
    simpa only [add_zero] using heq 0
  rw [hx]
  exact hy hr

private lemma admissible_small_shift {f : ℝ → ℝ} (hf : admissibleInput f)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x t : ℝ, |t| < δ → |f (x + t) - f x| < η := by
  have huc : UniformContinuousOn f (Icc (-1 : ℝ) (period + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.1.continuousOn
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min δ 1, lt_min hd zero_lt_one, ?_⟩
  intro x t ht
  obtain ⟨htδ, ht1⟩ := lt_min_iff.mp ht
  obtain ⟨htlo, hthi⟩ := abs_lt.mp ht1
  obtain ⟨r, hr, heq⟩ := reduce_to_period hf x
  have hx : f x = f r := by
    simpa only [add_zero] using heq 0
  have hr₀ : r ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith [hr.1, hr.2]
  have hr₁ : r + t ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith [hr.1, hr.2]
  rw [heq t, hx, ← Real.dist_eq]
  apply hδ <;> try assumption
  rw [Real.dist_eq, show r + t - r = t by ring]
  exact htδ

private lemma kernel_row_mass {χ K g} (h : KernelData χ K g) (w : ℝ) :
    (∫ a : ℝ, K w a) = 1 := by
  have hzero : χ 0 = 1 := h.flat 0 (by norm_num)
  simpa [wave, hzero] using h.transform w 0

private lemma shifted_product_integrable {f : ℝ → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ x : ℝ, |f x| ≤ B)
    {k : ℝ → ℂ} (hk : MeasureTheory.Integrable k) (x s : ℝ) :
    MeasureTheory.Integrable
      (fun a : ℝ => k a * Complex.ofReal (f (x + s * a))) := by
  have harg : Continuous (fun a : ℝ => x + s * a) := by
    fun_prop
  have hc : Continuous (fun a : ℝ => Complex.ofReal (f (x + s * a))) :=
    Complex.continuous_ofReal.comp (hf.comp harg)
  refine (hk.norm.mul_const B).mono'
    (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun a => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

private lemma approximation_along_strip {χ K g} (h : KernelData χ K g)
    {f : ℝ → ℝ} (hf : admissibleInput f)
    (Z : ℝ → ℂ) (hZ : ∀ s : ℝ, 0 < s → Z s ∈ strip s) :
    Tendsto
      (fun s : ℝ => convolve K s f (Z s) - Complex.ofReal (f (Z s).re))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨G, hG, hrows⟩ := h.rows
  obtain ⟨B, hB⟩ := admissible_bound hf
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s :=
    self_mem_nhdsWithin
  have hk (s : ℝ) (hs : 0 < s) (a : ℝ) :
      ‖K ((Z s).im / s) a‖ ≤ G a := by
    have hz : |(Z s).im| ≤ s := hZ s hs
    have hw : |(Z s).im / s| ≤ 32 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      linarith
    exact hrows _ hw a
  let F : ℝ → ℝ → ℂ := fun s a =>
    K ((Z s).im / s) a * Complex.ofReal (f ((Z s).re + s * a)) -
    K ((Z s).im / s) a * Complex.ofReal (f (Z s).re)
  have hnorm (s a : ℝ) :
      ‖F s a‖ =
        ‖K ((Z s).im / s) a‖ * |f ((Z s).re + s * a) - f (Z s).re| := by
    dsimp only [F]
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hint (s : ℝ) :
      MeasureTheory.Integrable
        (fun a : ℝ =>
          K ((Z s).im / s) a * Complex.ofReal (f ((Z s).re + s * a))) :=
    shifted_product_integrable hf.1 hB (h.integrable _) _ _
  have hconst (s : ℝ) :
      MeasureTheory.Integrable
        (fun a : ℝ =>
          K ((Z s).im / s) a * Complex.ofReal (f (Z s).re)) :=
    (h.integrable ((Z s).im / s)).mul_const _
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F s) volume := by
    refine Eventually.of_forall fun s => ?_
    exact ((hint s).sub (hconst s)).aestronglyMeasurable
  have hdom : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ᵐ a : ℝ, ‖F s a‖ ≤ G a * (B + B) := by
    filter_upwards [hpos] with s hs
    refine Eventually.of_forall fun a => ?_
    rw [hnorm]
    have hb : |f ((Z s).re + s * a) - f (Z s).re| ≤ B + B := by
      calc
        _ ≤ |f ((Z s).re + s * a)| + |f (Z s).re| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sub_le (f ((Z s).re + s * a)) (f (Z s).re))
        _ ≤ B + B := add_le_add (hB _) (hB _)
    exact mul_le_mul (hk s hs a) hb (abs_nonneg _)
      ((norm_nonneg _).trans (hk s hs a))
  have hlim (a : ℝ) :
      Tendsto (fun s : ℝ => F s a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hs₀ : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (fun s : ℝ => s * a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_mul] using hs₀.mul_const a
    refine Metric.tendsto_nhds.mpr ?_
    intro η hη
    have hga : 0 < |G a| + 1 := by positivity
    obtain ⟨δ, hd, hδ⟩ :=
      admissible_small_shift hf (η / (|G a| + 1)) (div_pos hη hga)
    filter_upwards [hpos, Metric.tendsto_nhds.mp hshift δ hd] with s hs ht
    rw [Real.dist_eq, sub_zero] at ht
    rw [dist_zero_right, hnorm]
    have hka : ‖K ((Z s).im / s) a‖ ≤ |G a| + 1 := by
      exact (hk s hs a).trans ((le_abs_self _).trans (by linarith))
    have hsmall := (lt_div_iff₀ hga).mp (hδ (Z s).re (s * a) ht)
    rw [mul_comm] at hsmall
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hka (abs_nonneg _)) hsmall
  have hconv :
      Tendsto (fun s : ℝ => ∫ a : ℝ, F s a)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _a : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a : ℝ => G a * (B + B)) hmeas hdom (hG.mul_const _) ?_
    exact Eventually.of_forall hlim
  have heq :
      (fun s : ℝ => ∫ a : ℝ, F s a) =
        (fun s : ℝ => convolve K s f (Z s) - Complex.ofReal (f (Z s).re)) := by
    funext s
    dsimp only [F, convolve]
    rw [integral_sub (hint s) (hconst s), integral_mul_const,
      kernel_row_mass h, one_mul]
  rw [integral_zero, heq] at hconv
  exact hconv

theorem uniform_approx {χ K g} (h : KernelData χ K g)
    {f : ℝ → ℝ} (hf : admissibleInput f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ strip s,
      ‖convolve K s f z - Complex.ofReal (f z.re)‖ ≤ ε := by
  classical
  let P : ℝ → ℂ → Prop := fun s z =>
    ‖convolve K s f z - Complex.ofReal (f z.re)‖ ≤ ε
  have hsel : ∀ s : ℝ, ∃ z : ℂ,
      (0 < s → z ∈ strip s) ∧ (P s z → ∀ y ∈ strip s, P s y) := by
    intro s
    by_cases hall : ∀ y ∈ strip s, P s y
    · refine ⟨0, ?_, fun _ => hall⟩
      intro hs
      simpa [strip] using hs.le
    · obtain ⟨z, hz⟩ := not_forall.mp hall
      have hmem : z ∈ strip s := by
        by_contra hn
        exact hz (fun hm => (hn hm).elim)
      exact ⟨z, fun _ => hmem, fun hp => (hz (fun _ => hp)).elim⟩
  choose Z hZ using hsel
  have ht := approximation_along_strip h hf Z (fun s => (hZ s).1)
  filter_upwards [Metric.tendsto_nhds.mp ht ε he] with s hs
  rw [dist_zero_right] at hs
  exact (hZ s).2 hs.le

end TwistBand
