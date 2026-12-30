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

private lemma aj_rows {f : Fn} {r C : ℝ}
    (hf : StripFunction r f) (hC : 0 < C)
    (hb : rowBound 2 f r C) (hv : |v| ≤ r) (a : ℝ) :
    LTwo (horizontalRow v) f C ∧
    LTwo (horizontalRow v) (back (a : ℂ) f) C := by
  have hc : ContinuousOn f (strip r) := by
    intro z hz
    exact (hf.1 z hz).continuousAt.continuousWithinAt
  have hsub : Continuous (fun z : ℂ => z - (a : ℂ)) :=
    continuous_id.sub continuous_const
  have hmap : MapsTo (fun z : ℂ => z - (a : ℂ)) (strip r) (strip r) := by
    intro z hz
    simpa [strip] using hz
  have hback : ContinuousOn (back (a : ℂ) f) (strip r) :=
    hc.comp hsub.continuousOn hmap
  refine ⟨row_two_of_bound hc hv hC hb, row_two_of_bound hback hv hC ?_⟩
  intro u hu
  rw [row_translate hc hf.2.1 hu 2 a]
  exact hb u hu

private lemma aj_local {f : Fn} {z w : ℂ}
    (hs : 0 < S) (hp : RowLoss.pointwise f (S/2) (S/2))
    (hz : z ∈ strip (S/2))
    (hw : w ∈ Metric.closedBall z (S/16)) :
    ‖f w - f z‖ ≤ ‖RowLoss.envelopeC f (S/2) z‖ := by
  have hn := (hp z hz).1
  have hd : ‖w - z‖ ≤ S/16 := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hw
  have hw' : w ∈ Metric.closedBall z (S/2/2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith
  have hz' : z ∈ Metric.closedBall z (S/2/2) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have hfac : 4 / (S/2) * (S/16) = (1/2 : ℝ) := by
    field_simp [hs.ne'] <;> ring
  calc
    ‖f w - f z‖
        ≤ (4 / (S/2) * RowLoss.envelope f (S/2) z) * ‖w-z‖ :=
      (hp z hz).2.2 w hw' z hz'
    _ ≤ (4 / (S/2) * RowLoss.envelope f (S/2) z) * (S/16) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (by positivity) hn)
    _ = (1/2 : ℝ) * RowLoss.envelope f (S/2) z := by
      rw [mul_right_comm, hfac]
    _ ≤ RowLoss.envelope f (S/2) z := by linarith
    _ ≤ ‖RowLoss.envelopeC f (S/2) z‖ :=
      Complex.re_le_norm (RowLoss.envelopeC f (S/2) z)

private lemma aj_sum {μ : Measure ℂ} {f g E : Fn}
    (hf : LTwo μ f (S^2*e^2))
    (hE : LTwo μ E (S^2*e^2))
    (hd : ∀ᵐ y ∂μ, ‖g y - f y‖ ≤ ‖E y‖) :
    LTwo μ g (4*S^2*e^2) := by
  have hdiff : LTwo μ (g - f) (S^2*e^2) :=
    hE.mono hd
  have hsum := hdiff.add hf
  rw [sub_add_cancel] at hsum
  apply hsum.weaken
  linarith only [hf.1]

theorem start_aj (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) (hv : |v| ≤ S/4) :
    let p := step L V A R Z α t
    LTwo (horizontalRow v) (p.A ∘ p.g) (4*S^2*e^2) ∧
    LTwo (horizontalRow v) (back p.t (p.A ∘ p.g)) (4*S^2*e^2) := by
  intro p
  change Moves p S e B at hm
  have hs := h.hs
  have he := h.he
  have hd : 0 < S/2 := by positivity
  have hC : 0 < S^2*e^2 := by positivity
  have hv' : |v| ≤ S/2 := by linarith
  have hvS : |v| ≤ S := by linarith
  have hrows := aj_rows h.lift.flux hC h.lift.boundA hvS α
  have hwidth : S/2 + S/2 = S := by ring
  have hflux : StripFunction (S/2 + S/2) A := by
    rw [hwidth]
    exact h.lift.flux
  have hbound : rowBound 2 A (S/2 + S/2) (S^2*e^2) := by
    rw [hwidth]
    exact h.lift.boundA
  have henv := row_envelope (r := S/2) (d := S/2)
    hd hC hflux hv' hbound α
  have hp : RowLoss.pointwise A (S/2) (S/2) :=
    circle_pointwise (r := S/2) (d := S/2) hd hflux.1
  have hsmall : B*S^2*e/16 ≤ S/16 := by
    have hbe : B*e ≤ 1 := h.fit.trans (by norm_num)
    have hs2 : S^2 ≤ S := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left h.hs1 hs.le
    linarith only [mul_le_mul_of_nonneg_right hbe (sq_nonneg S), hs2]
  constructor
  · refine aj_sum (g := p.A ∘ p.g) hrows.1 henv.1 ?_
    filter_upwards [horizontal_support hv'] with y hy
    have hw : p.g y ∈ Metric.closedBall y (S/16) := by
      rw [Metric.mem_closedBall, dist_eq_norm, Phase.Step.g, add_sub_cancel_left]
      exact (hm.w y hy).1.trans hsmall
    exact aj_local hs hp hy hw
  · refine aj_sum (g := back p.t (p.A ∘ p.g)) hrows.2 henv.2 ?_
    filter_upwards [horizontal_support hv, horizontal_support hv'] with y hy hy'
    have hz : y - (α : ℂ) ∈ strip (S/2) := by
      simpa [strip] using hy'
    have hw : p.g (y - p.t) ∈ Metric.closedBall (y - (α : ℂ)) (S/16) :=
      (hm.back y hy).2.1
    exact aj_local hs hp hz hw

end Origin

end TwistBand
