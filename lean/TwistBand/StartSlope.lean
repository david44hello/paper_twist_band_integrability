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

theorem start_slope (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) (hv : |v| ≤ S/4) :
    let p := step L V A R Z α t
    ∃ H : PhaseFn, LTwo (horizontalRow v) H (32*S*e) ∧
      ∀ᵐ y ∂(horizontalRow v), ‖p.mismatch p.A y‖ ≤ ‖H y‖ * ‖back p.t p.D y‖ := by
  intro p
  have hs := h.hs
  have he := h.he
  have he1 : e ≤ 1 := by
    have hle : 1 * e ≤ B * e := mul_le_mul_of_nonneg_right h.hb he.le
    linarith only [hle, h.fit]
  have hd : 0 < S / 2 := by positivity
  have hsum : S / 2 + S / 2 = S := by ring
  have hf : StripFunction (S / 2 + S / 2) A := by
    rw [hsum]
    exact h.lift.flux
  have hb : rowBound 2 A (S / 2 + S / 2) (S ^ 2 * e ^ 2) := by
    rw [hsum]
    exact h.lift.boundA
  have hv' : |v| ≤ S / 2 := by linarith only [hv, hs]
  have hrow := (row_envelope (r := S / 2) (d := S / 2)
    (B := S ^ 2 * e ^ 2) hd (by positivity) hf hv' hb α).2
  have hp : RowLoss.pointwise A (S / 2) (S / 2) :=
    circle_pointwise hd hf.1
  let c : ℝ := 4 / (S / 2)
  have hc : 0 ≤ c := div_nonneg (by norm_num) hd.le
  have hnorm (a : ℝ) (ha : 0 ≤ a) : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  let u : PhaseFn := fun _ => (c : ℂ)
  have hu : ∀ᵐ y ∂(horizontalRow v), ‖u y‖ ≤ c :=
    Eventually.of_forall fun _ => (hnorm c hc).le
  refine ⟨u * back (α : ℂ) (RowLoss.envelopeC A (S / 2)), ?_, ?_⟩
  · apply (hrow.mul_left hc hu).weaken
    calc
      c * (S ^ 2 * e ^ 2) = 8 * S * e * e := by
        dsimp [c]
        field_simp
        <;> ring
      _ ≤ 8 * S * e * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
      _ ≤ 32 * S * e := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 32) hs.le) he.le
  · have hm' : Moves p S e B := hm
    filter_upwards [horizontal_support hv] with y hy
    have hz : y - p.b ∈ strip (S / 2) := by
      change |(y - (α : ℂ)).im| ≤ S / 2
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      change |y.im| ≤ S / 4 at hy
      linarith only [hy, hs]
    have hloc := hp (y - p.b) hz
    have hback := hm'.back y hy
    have hwide : Metric.closedBall (y - p.b) (S / 16) ⊆
        Metric.closedBall (y - p.b) (S / 2 / 2) := by
      intro z hz'
      exact Metric.mem_closedBall.mpr
        ((Metric.mem_closedBall.mp hz').trans (by linarith only [hs]))
    have hdiff := hloc.2.2 _ (hwide hback.2.1) _ (hwide hback.2.2)
    have hdist : ‖p.g (y - p.t) - (p.g y - p.b)‖ = ‖back p.t p.D y‖ := by
      rw [Phase.back, norm_sub_rev, p.backward_argument y, add_sub_cancel_left]
    rw [hdist] at hdiff
    change ‖A (p.g (y - p.t)) - A (p.g y - p.b)‖ ≤
      ‖(c : ℂ) * (RowLoss.envelope A (S / 2) (y - p.b) : ℂ)‖ *
        ‖back p.t p.D y‖
    rw [norm_mul, hnorm c hc, hnorm _ hloc.1]
    exact hdiff

end Origin

end TwistBand
