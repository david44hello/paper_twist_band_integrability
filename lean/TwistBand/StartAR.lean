-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.ControlRow
public import TwistBand.PhaseMismatch
public import TwistBand.PhaseAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma moved_dominate_two {μ : Measure ℂ} {f g : Fn} {b c : ℝ}
    (hf : LTwo μ f b) (hc : 0 ≤ c)
    (hg : ∀ᵐ y ∂μ, ‖g y‖ ≤ c * ‖f y‖) :
    LTwo μ g (c * b) := by
  have hnorm : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hcf := hf.mul_left (u := fun _ : ℂ => (c : ℂ)) hc
    (Filter.Eventually.of_forall fun _ => hnorm.le)
  apply hcf.mono
  filter_upwards [hg] with y hy
  simpa only [Pi.mul_apply, norm_mul, hnorm] using hy

private lemma moved_change_bound {f : Fn} {r d : ℝ} {y w : ℂ}
    (hd : 0 < d) (hp : RowLoss.pointwise f r d)
    (hy : y ∈ strip r) (hw : ‖w - y‖ ≤ d/2) :
    ‖f w - f y‖ ≤ 4 * ‖RowLoss.envelopeC f d y‖ := by
  obtain ⟨hn, _, hlip⟩ := hp y hy
  have hw' : w ∈ Metric.closedBall y (d/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hw
  have hy' : y ∈ Metric.closedBall y (d/2) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  calc
    ‖f w - f y‖ ≤ (4/d * RowLoss.envelope f d y) * ‖w-y‖ :=
      hlip w hw' y hy'
    _ ≤ (4/d * RowLoss.envelope f d y) * d :=
      mul_le_mul_of_nonneg_left (hw.trans (by linarith))
        (mul_nonneg (by positivity) hn)
    _ = 4 * RowLoss.envelope f d y := by
      rw [mul_right_comm (4/d) (RowLoss.envelope f d y) d,
        div_mul_cancel₀ _ hd.ne']
    _ = 4 * ‖RowLoss.envelopeC f d y‖ := by
      rw [RowLoss.envelopeC, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hn]

theorem moved_errors (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) (hv : |v| ≤ S/4) :
    let p := step L V A R Z α t
    LTwo (horizontalRow v) ((p.A ∘ p.g) - p.A) (4*S^2*e^2) ∧
    LOne (horizontalRow v) ((p.R ∘ p.g) - p.R) (4*S^3*e^2) := by
  let p := step L V A R Z α t
  change LTwo (horizontalRow v) ((A ∘ p.g) - A) (4*S^2*e^2) ∧
    LOne (horizontalRow v) ((R ∘ p.g) - R) (4*S^3*e^2)
  have hs := h.hs
  have he := h.he
  have hd : 0 < S/2 := by positivity
  have hv' : |v| ≤ S/2 := by linarith
  have hsum : S/2 + S/2 = S := by ring
  have hsq : S^2 ≤ S := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left h.hs1 hs.le
  have hsize : B*S^2*e/16 ≤ S/2/2 := by
    calc
      B*S^2*e/16 = S^2*(B*e)/16 := by ring
      _ ≤ S^2*(1/64)/16 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h.fit (sq_nonneg S)) (by norm_num)
      _ ≤ S/2/2 := by linarith
  have hA : StripFunction (S/2 + S/2) A := by
    rw [hsum]
    exact h.lift.flux
  have hR : StripFunction (S/2 + S/2) R := by
    rw [hsum]
    exact h.lift.residue
  have henvA : LTwo (horizontalRow v) (RowLoss.envelopeC A (S/2))
      (S^2*e^2) := by
    have hbA : rowBound 2 A (S/2 + S/2) (S^2*e^2) := by
      rw [hsum]
      exact h.lift.boundA
    exact (row_envelope (r := S/2) (d := S/2) (B := S^2*e^2)
      hd (by positivity) hA hv' hbA α).1
  have henvR : LOne (horizontalRow v) (RowLoss.envelopeC R (S/2))
      (S^3*e^2) := by
    have hbR : rowBound 1 R (S/2 + S/2) (S^3*e^2) := by
      rw [hsum]
      exact h.lift.boundR
    exact row_envelope_one (r := S/2) (d := S/2) (B := S^3*e^2)
      hd (by positivity) hR hv' hbR
  have hchange (f : Fn) (hf : StripFunction (S/2 + S/2) f) :
      ∀ᵐ y ∂(horizontalRow v),
        ‖((f ∘ p.g) - f) y‖ ≤ 4 * ‖RowLoss.envelopeC f (S/2) y‖ := by
    have hp := circle_pointwise (f := f) (r := S/2) (d := S/2) hd hf.1
    filter_upwards [horizontal_support hv'] with y hy
    have hw : ‖p.g y - y‖ ≤ S/2/2 := by
      rw [Phase.Step.g, add_sub_cancel_left]
      exact (hm.w y hy).1.trans hsize
    exact moved_change_bound hd hp hy hw
  constructor
  · have ha := moved_dominate_two (g := (A ∘ p.g) - A)
      henvA (by norm_num : (0 : ℝ) ≤ 4) (hchange A hA)
    exact ha.change_bound (by ring)
  · have hr := henvR.dominate (g := (R ∘ p.g) - R)
      (by norm_num : (0 : ℝ) ≤ 4) (hchange R hR)
    exact hr.change_bound (by ring)

end Origin

end TwistBand
