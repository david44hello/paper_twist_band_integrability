-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma start_strip_convex (r : ℝ) : Convex ℝ (strip r) := by
  intro x hx z hz a b ha hb hab
  change |x.im| ≤ r at hx
  change |z.im| ≤ r at hz
  change |(a • x + b • z).im| ≤ r
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  calc
    |a * x.im + b * z.im| ≤ |a * x.im| + |b * z.im| :=
      abs_add_le _ _
    _ = a * |x.im| + b * |z.im| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hz hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma start_strip_mono {r s : ℝ} (hrs : r ≤ s) :
    strip r ⊆ strip s := by
  intro z hz
  exact (show |z.im| ≤ r from hz).trans hrs

theorem lift_change (h : Prepared L Ω V A R Z α M B S e) (hm : Moves (step L V A R Z α t) S e B) (y : ℂ) (hy : y ∈ strip (S/4)) :
    let p := step L V A R Z α t
    ‖p.W y - V y‖ ≤ M*B*S^2*e ∧ ‖deriv p.W y - deriv V y‖ ≤ 10*M*B*S*e := by
  intro p
  have hs : 0 < S := h.hs
  have he : 0 < e := h.he
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one h.hm
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one h.hb
  have hy2 : y ∈ strip (S/2) :=
    start_strip_mono (show S/4 ≤ S/2 by linarith) hy
  have hy3 : y ∈ strip (3*S/4) :=
    start_strip_mono (show S/4 ≤ 3*S/4 by linarith) hy
  have hg3 : p.g y ∈ strip (3*S/4) := hm.g y hy2
  have hsub : strip (3*S/4) ⊆ strip S :=
    start_strip_mono (by linarith)
  have hyS : y ∈ strip S := hsub hy3
  have hgS : p.g y ∈ strip S := hsub hg3
  have hdisp : ‖p.g y - y‖ ≤ B*S^2*e := by
    have hw : ‖p.w y‖ ≤ B*S^2*e/16 := (hm.w y hy2).1
    rw [show p.g y - y = p.w y by
      unfold Phase.Step.g
      ring]
    linarith only [hw, show 0 ≤ B*S^2*e by positivity]
  have hspeed : ∀ z ∈ strip S, ‖deriv V z‖ ≤ M :=
    fun z hz => (h.bounds.speed z hz).2.1
  have hdiff : ∀ z ∈ strip S, DifferentiableAt ℂ V z :=
    fun z hz => (h.lift.lift.an z hz).differentiableAt
  constructor
  · change ‖V (p.g y) - V y‖ ≤ M*B*S^2*e
    calc
      ‖V (p.g y) - V y‖ ≤ M * ‖p.g y - y‖ :=
        (start_strip_convex S).norm_image_sub_le_of_norm_deriv_le
          hdiff hspeed hyS hgS
      _ ≤ M * (B*S^2*e) :=
        mul_le_mul_of_nonneg_left hdisp hM.le
      _ = M*B*S^2*e := by ring
  · have han : AnalyticOnNhd ℂ (deriv V) (strip S) :=
      fun z hz => (h.lift.lift.an z hz).deriv
    have hwidth : 3*S/4 + S/4 = S := by ring
    have hchange :
        ‖deriv V (p.g y) - deriv V y‖ ≤ M/(S/4) * ‖p.g y - y‖ := by
      refine phase_change_bound (f := deriv V) (r := 3*S/4)
        (d := S/4) (B := M) (by positivity) ?_ ?_ y (p.g y) hy3 hg3
      · rw [hwidth]
        exact han
      · rw [hwidth]
        exact hspeed
    have hchange' :
        ‖deriv V (p.g y) - deriv V y‖ ≤ 4*M*B*S*e := by
      calc
        ‖deriv V (p.g y) - deriv V y‖
            ≤ M/(S/4) * ‖p.g y - y‖ := hchange
        _ ≤ M/(S/4) * (B*S^2*e) :=
          mul_le_mul_of_nonneg_left hdisp (by positivity)
        _ = 4*M*B*S*e := by
          field_simp <;> ring
    have hdg : ‖deriv p.g y - 1‖ ≤ B*S^2*e :=
      (hm.dg y hy2).2
    have hinput : p.InputAt y := hm.input y hy
    have hchain : deriv p.W y = deriv V (p.g y) * deriv p.g y :=
      p.W_deriv y hinput.dv hinput.dw
    have hsmall : M * (B*S^2*e) ≤ M*B*S*e := by
      calc
        M * (B*S^2*e) = M*B*S*e * S := by ring
        _ ≤ M*B*S*e * 1 :=
          mul_le_mul_of_nonneg_left h.hs1 (by positivity)
        _ = M*B*S*e := mul_one _
    calc
      ‖deriv p.W y - deriv V y‖ =
          ‖deriv V (p.g y) * (deriv p.g y - 1) +
            (deriv V (p.g y) - deriv V y)‖ := by
        rw [hchain]
        congr 1
        ring
      _ ≤ ‖deriv V (p.g y) * (deriv p.g y - 1)‖ +
          ‖deriv V (p.g y) - deriv V y‖ :=
        norm_add_le _ _
      _ ≤ M * (B*S^2*e) + 4*M*B*S*e := by
        rw [norm_mul]
        exact add_le_add
          (mul_le_mul (hspeed _ hgS) hdg (norm_nonneg _) hM.le)
          hchange'
      _ ≤ 10*M*B*S*e := by
        linarith only [hsmall, show 0 ≤ M*B*S*e by positivity]

end Origin

end TwistBand
