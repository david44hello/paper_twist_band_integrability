-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division Phase

theorem elementary_phase_bounds {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip (r+4*(η*s)))) :
    let p := make L α V A R w
    ∀ y ∈ strip (r+η*s), ‖deriv p.g y‖ ≤ 2 ∧
      ‖(deriv p.g - 1) y‖ ≤ (k/η)*e ∧
      ‖((p.a ∘ p.g) - p.a) y‖ ≤ (M*k/η)*e ∧
      ‖p.mismatch p.a y‖ ≤ (M/(η*s))*‖back p.t p.D y‖ ∧
      ‖(p.a ∘ p.g) y‖ ≤ M ∧ ‖back p.t (p.a ∘ p.g) y‖ ≤ M := by
  intro p y hy
  have hs : 0 < s := h.hs
  have hη : 0 < η := h.hη
  have hd : 0 < η*s := mul_pos hη hs
  have hM : 0 ≤ M := le_trans zero_le_one h.hM
  have hsmall : k*s*e ≤ η*s := by
    calc
      k*s*e = k*e*s := by ring
      _ ≤ η*s := mul_le_mul_of_nonneg_right
        (by linarith only [h.small, hη]) hs.le
  have hke : (k/η)*e ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hη]
    linarith only [h.small, hη]
  have inc : ∀ {u v : ℝ}, u ≤ v → strip u ⊆ strip v := by
    intro u v huv z hz
    exact le_trans (show |z.im| ≤ u from hz) huv
  have h12 : strip (r+η*s) ⊆ strip (r+2*(η*s)) :=
    inc (by linarith only [hd])
  have h23 : strip (r+2*(η*s)) ⊆ strip (r+2*(η*s)+η*s) :=
    inc (by linarith only [hd])
  have h34 : strip (r+2*(η*s)+η*s) ⊆ strip (r+4*(η*s)) :=
    inc (by linarith only [hd])
  have htranslate : ∀ {z : ℂ} {b : ℝ}, z ∈ strip b →
      z - (α : ℂ) ∈ strip b := by
    intro z b hz
    change |(z - (α : ℂ)).im| ≤ b
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hz
  have hmove : ∀ z ∈ strip (r+η*s), ‖p.g z - z‖ ≤ k*s*e := by
    intro z hz
    rw [Phase.Step.g, add_sub_cancel_left]
    exact h.hw.size z (h12 hz)
  have hg : ∀ z ∈ strip (r+η*s), p.g z ∈ strip (r+2*(η*s)) := by
    intro z hz
    have hdisp : |(p.g z - z).im| ≤ η*s :=
      (Complex.abs_im_le_norm _).trans ((hmove z hz).trans hsmall)
    change |(p.g z).im| ≤ r+2*(η*s)
    calc
      |(p.g z).im| = |(p.g z - z).im + z.im| := by
        rw [Complex.sub_im, sub_add_cancel]
      _ ≤ |(p.g z - z).im| + |z.im| := abs_add_le _ _
      _ ≤ η*s + (r+η*s) :=
        add_le_add hdisp (show |z.im| ≤ r+η*s from hz)
      _ = r+2*(η*s) := by ring
  have hwidth : r+η*s+η*s = r+2*(η*s) := by ring
  have hdw : supBound (deriv p.w) (r+η*s) (k*s*e/(η*s)) := by
    refine phase_cauchy hd ?_ ?_
    · rw [hwidth]
      exact h.hw.regular.1
    · rw [hwidth]
      exact h.hw.size
  have hwd : ‖deriv p.w y‖ ≤ (k/η)*e := by
    calc
      ‖deriv p.w y‖ ≤ k*s*e/(η*s) := hdw y hy
      _ = (k/η)*e := by
        field_simp [hs.ne', hη.ne'] <;> ring
  have hw : DifferentiableAt ℂ p.w y :=
    (h.hw.regular.1 y (h12 hy)).differentiableAt
  have hdg : deriv p.g y = 1 + deriv p.w y :=
    (p.g_hasDerivAt y hw).deriv
  have hca : AnalyticOnNhd ℂ p.a (strip (r+2*(η*s)+η*s)) := by
    intro z hz
    exact ha z (h34 hz)
  have hcb : supBound p.a (r+2*(η*s)+η*s) M := by
    intro z hz
    exact (h.hb.coef z (h34 hz)).2.1
  have hchange := phase_change_bound (r := r+2*(η*s)) hd hca hcb
  have hym : y - p.t ∈ strip (r+η*s) := htranslate hy
  have hgym : p.g (y - p.t) ∈ strip (r+2*(η*s)) := hg _ hym
  have hgyb : p.g y - p.b ∈ strip (r+2*(η*s)) :=
    htranslate (hg y hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdg]
    calc
      ‖1 + deriv p.w y‖ ≤ ‖(1 : ℂ)‖ + ‖deriv p.w y‖ :=
        norm_add_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith only [hwd, hke]
  · change ‖deriv p.g y - 1‖ ≤ (k/η)*e
    rw [hdg, add_sub_cancel_left]
    exact hwd
  · change ‖p.a (p.g y) - p.a y‖ ≤ (M*k/η)*e
    calc
      ‖p.a (p.g y) - p.a y‖ ≤ M/(η*s) * ‖p.g y - y‖ :=
        hchange y (p.g y) (h12 hy) (hg y hy)
      _ ≤ M/(η*s) * (k*s*e) :=
        mul_le_mul_of_nonneg_left (hmove y hy) (div_nonneg hM hd.le)
      _ = (M*k/η)*e := by
        field_simp [hs.ne', hη.ne'] <;> ring
  · have heq : p.g (y - p.t) - (p.g y - p.b) = -back p.t p.D y := by
      rw [p.backward_argument y]
      unfold back
      ring
    change ‖p.a (p.g (y - p.t)) - p.a (p.g y - p.b)‖ ≤
      (M/(η*s))*‖back p.t p.D y‖
    calc
      ‖p.a (p.g (y - p.t)) - p.a (p.g y - p.b)‖ ≤
          M/(η*s) * ‖p.g (y - p.t) - (p.g y - p.b)‖ :=
        hchange _ _ hgyb hgym
      _ = (M/(η*s))*‖back p.t p.D y‖ := by
        rw [heq, norm_neg]
  · exact hcb (p.g y) (h23 (hg y hy))
  · exact hcb (p.g (y - p.t)) (h23 hgym)

end TwistBand
