-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.FixedTaylorF
public import TwistBand.FixedTaylorB
public import TwistBand.CauchyRemainder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem start_coeff (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip S)) :
    let p := step L V A R Z α t
    ∀ y ∈ strip (S/4), ‖((p.a ∘ p.g) - p.a) y‖ ≤ (4*M*B)*e ∧
       ‖p.mismatch p.a y‖ ≤ (4*M/S) * ‖back p.t p.D y‖ := by
  intro p y hy
  have hs := h.hs
  have he := h.he
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one h.hm
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one h.hb
  have hwidth : 3*S/4 + S/4 = S := by ring
  have ha' : AnalyticOnNhd ℂ (coeff L V α) (strip (3*S/4 + S/4)) := by
    rw [hwidth]
    exact ha
  have hb' : supBound (coeff L V α) (3*S/4 + S/4) M := by
    rw [hwidth]
    intro z hz
    exact (h.bounds.coef z hz).2.1
  have hscale : M / (S/4) = 4*M/S := by
    field_simp <;> ring
  have hc : ∀ z w : ℂ, z ∈ strip (3*S/4) → w ∈ strip (3*S/4) →
      ‖p.a w - p.a z‖ ≤ (4*M/S) * ‖w-z‖ := by
    intro z w hz hw
    have hc' := phase_change_bound (f := coeff L V α)
      (r := 3*S/4) (d := S/4) (B := M) (by positivity)
      ha' hb' z w hz hw
    rw [hscale] at hc'
    exact hc'
  have hy₂ : y ∈ strip (S/2) := by
    change |y.im| ≤ S/4 at hy
    change |y.im| ≤ S/2
    linarith
  have hy₃ : y ∈ strip (3*S/4) := by
    change |y.im| ≤ S/4 at hy
    change |y.im| ≤ 3*S/4
    linarith
  have hg : p.g y ∈ strip (3*S/4) := hm.g y hy₂
  constructor
  · change ‖p.a (p.g y) - p.a y‖ ≤ (4*M*B)*e
    have hw : ‖p.w y‖ ≤ B*S^2*e/16 := (hm.w y hy₂).1
    have hdist : p.g y - y = p.w y := by
      unfold Phase.Step.g
      abel
    calc
      ‖p.a (p.g y) - p.a y‖ ≤ (4*M/S) * ‖p.g y - y‖ :=
        hc y (p.g y) hy₃ hg
      _ = (4*M/S) * ‖p.w y‖ := by rw [hdist]
      _ ≤ (4*M/S) * (B*S^2*e) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [norm_nonneg (p.w y)]
      _ = (4*M*B)*e*S := by
        field_simp <;> ring
      _ ≤ (4*M*B)*e := by
        exact mul_le_of_le_one_right (by positivity) h.hs1
  · have hym : y - p.t ∈ strip (S/2) := (hm.back y hy).1
    have hgm : p.g (y - p.t) ∈ strip (3*S/4) :=
      hm.g (y - p.t) hym
    have harg : p.g (y - p.t) + back p.t p.D y ∈ strip (3*S/4) := by
      change p.g (y - p.t) + p.D (y - p.t) ∈ strip (3*S/4)
      rw [← p.backward_argument y]
      change |(p.g y - (α : ℂ)).im| ≤ 3*S/4
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hg
    have hdiff := hc (p.g (y - p.t))
      (p.g (y - p.t) + back p.t p.D y) hgm harg
    rw [add_sub_cancel_left] at hdiff
    rw [p.mismatch_eq, norm_sub_rev]
    exact hdiff

end Origin

end TwistBand
