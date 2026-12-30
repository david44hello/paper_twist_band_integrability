-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.EnvelopeRows
public import TwistBand.EnvelopeLocal
public import TwistBand.RowTranslate
public import TwistBand.PhaseNormBridge
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division Phase RowLoss

private lemma ar_back_mem {r : ℝ} {z : ℂ} (a : ℝ)
    (hz : z ∈ strip r) : z - (a : ℂ) ∈ strip r := by
  simpa only [strip, Set.mem_setOf_eq, Complex.sub_im,
    Complex.ofReal_im, sub_zero] using hz

private lemma ar_envelope_periodic {f : Fn}
    (hp : Function.Periodic f (period : ℂ)) (d : ℝ) :
    Function.Periodic (envelopeC f d) (period : ℂ) := by
  intro z
  have heq :
      (fun θ : ℝ =>
        ‖f (z + (period : ℂ) + (d : ℂ) * Complex.exp (θ * Complex.I))‖) =
      (fun θ : ℝ =>
        ‖f (z + (d : ℂ) * Complex.exp (θ * Complex.I))‖) := by
    funext θ
    rw [add_right_comm z (period : ℂ), hp _]
  unfold envelopeC envelope
  rw [heq]

private lemma ar_envelope_control {f : Fn} {r d B : ℝ} {p : ℕ}
    (hp : p = 1 ∨ p = 2) (hd : 0 < d)
    (hf : StripFunction (r + 4*d) f)
    (hb : rowBound p f (r + 4*d) B) :
    ContinuousOn (envelopeC f d) (strip (r + 2*d)) ∧
    rowBound p (envelopeC f d) (r + 2*d) B ∧
    pointwise f (r + 2*d) d := by
  have hle : r + 2*d + d ≤ r + 4*d := by
    linarith
  have ha : StripFunction (r + 2*d + d) f :=
    strip_restrict hle hf
  have hc : ContinuousOn f (strip (r + 2*d + d)) := by
    intro z hz
    exact (ha.1 z hz).continuousAt.continuousWithinAt
  have hb' : rowBound p f (r + 2*d + d) B := by
    intro u hu
    exact hb u (hu.trans hle)
  exact ⟨envelope_continuous hd hc, circle_rows hp hd ha hb',
    circle_pointwise hd ha.1⟩

private lemma ar_back_two {f : Fn} {r v B : ℝ}
    (hc : ContinuousOn f (strip r))
    (hp : Function.Periodic f (period : ℂ))
    (hv : |v| ≤ r) (hb : 0 < B)
    (hr : rowBound 2 f r B) (a : ℝ) :
    LTwo (horizontalRow v) (back a f) B := by
  have hsub : Continuous (fun y : ℂ => y - (a : ℂ)) :=
    continuous_id.sub continuous_const
  have hback : ContinuousOn (back a f) (strip r) := by
    exact hc.comp hsub.continuousOn (fun _ hz => ar_back_mem a hz)
  apply row_two_of_bound hback hv hb
  intro u hu
  rw [row_translate hc hp hu 2 a]
  exact hr u hu

private lemma ar_dominate_two {μ : Measure ℂ} {f g : Fn} {B c : ℝ}
    (hf : LTwo μ f B) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂μ, ‖g y‖ ≤ c * ‖f y‖) :
    LTwo μ g (c * B) := by
  have hnorm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hconst : ∀ᵐ _y ∂μ, ‖(c : ℂ)‖ ≤ c :=
    Eventually.of_forall (fun _ => hnorm.le)
  apply (hf.mul_left (u := fun _ => (c : ℂ)) hc hconst).mono
  filter_upwards [h] with y hy
  simpa only [Pi.mul_apply, norm_mul, hnorm] using hy

private lemma ar_change_le {f g : Fn} {r d B : ℝ}
    (hd : 0 < d) (hp : pointwise f r d)
    (hm : moves g r B) (hb : B ≤ d/2)
    (z : ℂ) (hz : z ∈ strip r) :
    ‖f (g z) - f z‖ ≤ (4/d * B) * ‖envelopeC f d z‖ := by
  obtain ⟨hn, _, hlip⟩ := hp z hz
  have hg : g z ∈ Metric.closedBall z (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    exact (hm z hz).trans hb
  have hz' : z ∈ Metric.closedBall z (d/2) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  calc
    ‖f (g z) - f z‖ ≤ (4/d * envelope f d z) * ‖g z - z‖ :=
      hlip (g z) hg z hz'
    _ ≤ (4/d * envelope f d z) * B :=
      mul_le_mul_of_nonneg_left (hm z hz) (mul_nonneg (by positivity) hn)
    _ = (4/d * B) * ‖envelopeC f d z‖ := by
      rw [envelopeC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      ring

theorem ar_changes {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e v : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w)
    (hv : |v| ≤ r+η*s) :
    let p := make L α V A R w
    LTwo (horizontalRow v) ((p.A ∘ p.g) - p.A) ((4*k/η)*s^2*e^2) ∧
    LTwo (horizontalRow v) (back p.t ((p.A ∘ p.g) - p.A)) ((4*k/η)*s^2*e^2) ∧
    LOne (horizontalRow v) ((p.R ∘ p.g) - p.R) ((4*k/η)*s^3*e^2) := by
  intro p
  have hs := h.hs
  have he := h.he
  have hη := h.hη
  have hk : 0 ≤ k := zero_le_one.trans h.hk
  have hd : 0 < η*s := mul_pos hη hs
  have hv' : |v| ≤ r + 2*(η*s) := by
    linarith only [hv, hd]
  have hsmall : k*s*e ≤ η*s/8 := by
    linarith only [mul_le_mul_of_nonneg_right h.small hs.le]
  have hhalf : k*s*e ≤ η*s/2 := by
    linarith only [hsmall, hd]
  have hm : moves p.g (r + 2*(η*s)) (k*s*e) := by
    intro z hz
    change ‖z + w z - z‖ ≤ k*s*e
    rw [show z + w z - z = w z by abel]
    exact h.hw.size z hz
  obtain ⟨hAc, hAb, hAp⟩ :=
    ar_envelope_control (p := 2) (Or.inr rfl) hd h.hp.flux h.hp.boundA
  obtain ⟨hRc, hRb, hRp⟩ :=
    ar_envelope_control (p := 1) (Or.inl rfl) hd h.hp.residue h.hp.boundR
  have hB : 0 < s^2*e := by positivity
  have hAt := row_two_of_bound hAc hv' hB hAb
  have hAt' := ar_back_two hAc
    (ar_envelope_periodic h.hp.flux.2.1 (η*s)) hv' hB hAb α
  have hRt := row_one_of_bound hRc hv' hRb
  have hc : 0 ≤ 4/(η*s) * (k*s*e) := by positivity
  have hfactor : 4/(η*s) * (k*s*e) = 4*k/η * e := by
    field_simp <;> ring
  have hscale (n : ℕ) :
      (4/(η*s) * (k*s*e)) * (s^n*e) = (4*k/η)*s^n*e^2 := by
    rw [hfactor]
    ring
  rw [← hscale 2, ← hscale 3]
  refine ⟨ar_dominate_two hAt hc ?_, ar_dominate_two hAt' hc ?_,
    hRt.dominate hc ?_⟩
  · filter_upwards [horizontal_support hv'] with y hy
    exact ar_change_le hd hAp hm hhalf y hy
  · filter_upwards [horizontal_support hv'] with y hy
    exact ar_change_le hd hAp hm hhalf (y - (α : ℂ)) (ar_back_mem α hy)
  · filter_upwards [horizontal_support hv'] with y hy
    exact ar_change_le hd hRp hm hhalf y hy

end TwistBand
