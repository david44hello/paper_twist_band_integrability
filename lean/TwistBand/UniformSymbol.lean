-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Symbol

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral

private lemma symbol_joint_smooth {χ : ℝ → ℝ} (h : Symbol χ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => symbolAt χ p.1 p.2) := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => -period * p.2) :=
    contDiff_const.mul contDiff_snd
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 * period * p.2) :=
    (contDiff_fst.mul contDiff_const).mul contDiff_snd
  exact Complex.ofRealCLM.contDiff.comp
    ((h.smooth.comp hl).mul (Real.contDiff_exp.comp hr))

private lemma joint_smooth_deriv {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (f p.1) p.2) := by
  let F : ℝ × ℝ → ℂ := fun p => f p.1 p.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hf
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  have heq : (fun p : ℝ × ℝ => deriv (f p.1) p.2) =
      (fun p : ℝ × ℝ => fderiv ℝ F p (0, 1)) := by
    funext p
    obtain ⟨w, x⟩ := p
    have hp : HasDerivAt (fun t : ℝ => (w, t)) (0, 1) x :=
      (hasDerivAt_const x w).prodMk (hasDerivAt_id' x)
    have ho : HasFDerivAt F (fderiv ℝ F (w, x)) ((fun t : ℝ => (w, t)) x) :=
      (hF.differentiable (by simp) (w, x)).hasFDerivAt
    have hc : HasDerivAt (f w) (fderiv ℝ F (w, x) (0, 1)) x :=
      ho.comp_hasDerivAt x hp
    exact hc.deriv
  rw [heq]
  exact hd.clm_apply contDiff_const

private lemma symbol_zero_outside {χ : ℝ → ℝ} (h : Symbol χ)
    (w x : ℝ) (hx : 1 < |x|) : symbolAt χ w x = 0 := by
  have hp : 1 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have ht : 1 < |-period * x| := by
    rw [abs_mul, abs_neg, abs_of_pos (lt_trans zero_lt_one hp)]
    exact hx.trans_le (le_mul_of_one_le_left (abs_nonneg x) hp.le)
  unfold symbolAt
  rw [h.support (-period * x) ht, zero_mul, Complex.ofReal_zero]

private lemma deriv_zero_outside {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, 1 < |x| → f x = 0)
    (x : ℝ) (hx : 1 < |x|) : deriv f x = 0 := by
  have ho : IsOpen {y : ℝ | 1 < |y|} :=
    isOpen_lt continuous_const continuous_id.abs
  have hn : {y : ℝ | 1 < |y|} ∈ 𝓝 x := ho.mem_nhds hx
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [hn] with y hy
    exact hf y hy
  rw [he.deriv_eq]
  simp

private lemma uniform_integral_of_joint_continuous {f : ℝ → ℝ → ℂ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hs : ∀ w x : ℝ, 1 < |x| → f w x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, |w| ≤ 32 →
      MeasureTheory.Integrable (f w) ∧ (∫ x, ‖f w x‖) ≤ C := by
  have hk : IsCompact (Icc (-32 : ℝ) 32 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ => B)
  have hconst : IntegrableOn (fun _ : ℝ => B) (Icc (-1 : ℝ) 1) volume :=
    continuous_const.integrableOn_Icc
  have hg : MeasureTheory.Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).2 hconst
  refine ⟨max 1 (∫ x, g x), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro w hw
  have hw' : w ∈ Icc (-32 : ℝ) 32 := abs_le.mp hw
  have hbound : ∀ x : ℝ, ‖f w x‖ ≤ g x := by
    intro x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · have hbx : ‖f w x‖ ≤ B := hB (w, x) ⟨hw', hx⟩
      simpa [g, hx] using hbx
    · have hx' : 1 < |x| :=
        lt_of_not_ge (fun hle => hx (abs_le.mp hle))
      simp [g, hx, hs w x hx']
  have hpair : Continuous (fun x : ℝ => (w, x)) :=
    continuous_const.prodMk continuous_id
  have hcw : Continuous (f w) := hf.comp hpair
  have hi : MeasureTheory.Integrable (f w) :=
    hg.mono' hcw.aestronglyMeasurable (Eventually.of_forall hbound)
  exact ⟨hi, (integral_mono hi.norm hg hbound).trans (le_max_right _ _)⟩

theorem uniform_fourier_derivatives {χ : ℝ → ℝ} (h : Symbol χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, |w| ≤ 32 →
      ContDiff ℝ 2 (symbolAt χ w) ∧
      MeasureTheory.Integrable (symbolAt χ w) ∧
      MeasureTheory.Integrable (deriv (symbolAt χ w)) ∧
      MeasureTheory.Integrable (deriv (deriv (symbolAt χ w))) ∧
      (∫ x, ‖symbolAt χ w x‖) ≤ C ∧
      (∫ x, ‖deriv (deriv (symbolAt χ w)) x‖) ≤ C := by
  have hj := symbol_joint_smooth h
  have hj₁ := joint_smooth_deriv (f := symbolAt χ) hj
  have hj₂ := joint_smooth_deriv (f := fun w => deriv (symbolAt χ w)) hj₁
  have hs₀ : ∀ w x : ℝ, 1 < |x| → symbolAt χ w x = 0 :=
    symbol_zero_outside h
  have hs₁ : ∀ w x : ℝ, 1 < |x| → deriv (symbolAt χ w) x = 0 :=
    fun w => deriv_zero_outside (hs₀ w)
  have hs₂ : ∀ w x : ℝ, 1 < |x| → deriv (deriv (symbolAt χ w)) x = 0 :=
    fun w => deriv_zero_outside (hs₁ w)
  obtain ⟨C₀, hC₀, hb₀⟩ :=
    uniform_integral_of_joint_continuous (f := symbolAt χ) hj.continuous hs₀
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    uniform_integral_of_joint_continuous
      (f := fun w => deriv (symbolAt χ w)) hj₁.continuous hs₁
  obtain ⟨C₂, hC₂, hb₂⟩ :=
    uniform_integral_of_joint_continuous
      (f := fun w => deriv (deriv (symbolAt χ w))) hj₂.continuous hs₂
  refine ⟨max C₀ C₂, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro w hw
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (w, x)) :=
    contDiff_const.prodMk contDiff_id
  have hrow : ContDiff ℝ (⊤ : ℕ∞) (symbolAt χ w) := hj.comp hpair
  exact ⟨hrow.of_le (by simp),
    (hb₀ w hw).1, (hb₁ w hw).1, (hb₂ w hw).1,
    (hb₀ w hw).2.trans (le_max_left _ _),
    (hb₂ w hw).2.trans (le_max_right _ _)⟩

end TwistBand
