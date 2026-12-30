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

private lemma mismatch_back_mem {r : ℝ} {z : ℂ}
    (hz : z ∈ strip r) (a : ℝ) :
    z - (a : ℂ) ∈ strip r := by
  change |(z - (a : ℂ)).im| ≤ r
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact hz

private lemma mismatch_envelope_periodic {f : Fn}
    (hp : Function.Periodic f (period : ℂ)) (d : ℝ) :
    Function.Periodic (envelopeC f d) (period : ℂ) := by
  intro z
  have heq (u : ℂ) :
      f (z + (period : ℂ) + u) = f (z + u) := by
    rw [add_right_comm z (period : ℂ) u, hp (z + u)]
  simp only [envelopeC, envelope, heq]

private lemma mismatch_envelope_row {f : Fn} {r d B v : ℝ}
    (hd : 0 < d) (ha : StripFunction (r+d) f)
    (hb : rowBound 2 f (r+d) B) (hB : 0 < B)
    (hv : |v| ≤ r) (a : ℝ) :
    LTwo (horizontalRow v) (back (a : ℂ) (envelopeC f d)) B := by
  have hf : ContinuousOn f (strip (r+d)) := by
    intro z hz
    exact (ha.1 z hz).continuousAt.continuousWithinAt
  have hc : ContinuousOn (envelopeC f d) (strip r) :=
    envelope_continuous hd hf
  have hp : Function.Periodic (envelopeC f d) (period : ℂ) :=
    mismatch_envelope_periodic ha.2.1 d
  have ht : ContinuousOn (fun z : ℂ => z - (a : ℂ)) (strip r) := by
    exact (continuous_id.sub continuous_const).continuousOn
  have hback : ContinuousOn (back (a : ℂ) (envelopeC f d)) (strip r) := by
    exact hc.comp ht (fun _ hz => mismatch_back_mem hz a)
  have hrows : rowBound 2 (envelopeC f d) r B :=
    circle_rows (Or.inr rfl) hd ha hb
  refine row_two_of_bound hback hv hB ?_
  intro u hu
  rw [row_translate hc hp hu 2 a]
  exact hrows u hu

private lemma mismatch_pointwise (p : Phase.Step) {r d : ℝ}
    (heq : p.b = p.t) (hd : 0 < d)
    (hp : pointwise p.A r d) (y : ℂ)
    (hy : y - p.t ∈ strip r)
    (hm : ‖p.w (y - p.t)‖ ≤ d/2)
    (hw : ‖p.w y‖ ≤ d/2) :
    ‖p.mismatch p.A y‖ ≤
      ‖((4 / d : ℝ) : ℂ) * back p.t (envelopeC p.A d) y‖ *
        ‖back p.t p.D y‖ := by
  have h₁ : p.g (y - p.t) ∈ Metric.closedBall (y - p.t) (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, Phase.Step.g,
      show y - p.t + p.w (y - p.t) - (y - p.t) = p.w (y - p.t) by abel]
    exact hm
  have h₂ : p.g y - p.b ∈ Metric.closedBall (y - p.t) (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, heq, Phase.Step.g,
      show y + p.w y - p.t - (y - p.t) = p.w y by abel]
    exact hw
  have hdiff :
      ‖p.g (y - p.t) - (p.g y - p.b)‖ = ‖back p.t p.D y‖ := by
    rw [p.backward_argument y,
      show p.g (y - p.t) - (p.g (y - p.t) + p.D (y - p.t)) =
        -p.D (y - p.t) by abel, norm_neg]
    rfl
  obtain ⟨hn, _, hlip⟩ := hp (y - p.t) hy
  have hc : 0 ≤ 4 / d := by positivity
  have hnorm :
      ‖((4 / d : ℝ) : ℂ) * back p.t (envelopeC p.A d) y‖ =
        4 / d * envelope p.A d (y - p.t) := by
    simp only [back, envelopeC, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc, abs_of_nonneg hn]
  rw [hnorm, ← hdiff]
  exact hlip _ h₁ _ h₂

theorem mismatch_control {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e v : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w) (hv : |v| ≤ r+η*s) :
    let p := make L α V A R w
    ∃ H : PhaseFn, LTwo (horizontalRow v) H ((4/η)*s*e) ∧
      ∀ᵐ y ∂(horizontalRow v), ‖p.mismatch p.A y‖ ≤ ‖H y‖ * ‖back p.t p.D y‖ := by
  intro p
  have hd : 0 < η*s := mul_pos h.hη h.hs
  have hwidth : (r+η*s)+η*s ≤ r+4*(η*s) := by
    linarith only [hd]
  have ha : StripFunction ((r+η*s)+η*s) A :=
    strip_restrict hwidth h.hp.flux
  have hb : rowBound 2 A ((r+η*s)+η*s) (s^2*e) := by
    intro u hu
    exact h.hp.boundA u (hu.trans hwidth)
  have hB : 0 < s^2*e := mul_pos (pow_pos h.hs 2) h.he
  have hrow : LTwo (horizontalRow v)
      (back (α : ℂ) (envelopeC A (η*s))) (s^2*e) :=
    mismatch_envelope_row hd ha hb hB hv α
  have hpoint : pointwise A (r+η*s) (η*s) :=
    circle_pointwise hd ha.1
  have hsmall : k*s*e ≤ η*s/2 := by
    calc
      k*s*e = k*e*s := by ring
      _ ≤ η/8*s := mul_le_mul_of_nonneg_right h.small h.hs.le
      _ ≤ η*s/2 := by linarith only [hd]
  have hsize : ∀ z ∈ strip (r+η*s), ‖w z‖ ≤ η*s/2 := by
    intro z hz
    refine (h.hw.size z ?_).trans hsmall
    change |z.im| ≤ r+η*s at hz
    change |z.im| ≤ r+2*(η*s)
    linarith only [hz, hd]
  let u : PhaseFn := fun _ => ((4 / (η*s) : ℝ) : ℂ)
  have hc : 0 ≤ 4 / (η*s) := div_nonneg (by norm_num) hd.le
  have hu : ∀ᵐ y ∂(horizontalRow v), ‖u y‖ ≤ 4 / (η*s) := by
    apply Filter.Eventually.of_forall
    intro y
    change ‖((4 / (η*s) : ℝ) : ℂ)‖ ≤ 4 / (η*s)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  refine ⟨u * back (α : ℂ) (envelopeC A (η*s)), ?_, ?_⟩
  · apply (hrow.mul_left hc hu).change_bound
    have hs := h.hs
    have hη := h.hη
    field_simp <;> ring
  · filter_upwards [horizontal_support hv] with y hy
    have hym := mismatch_back_mem hy α
    exact mismatch_pointwise p rfl hd hpoint y hym
      (hsize _ hym) (hsize _ hy)

end TwistBand
