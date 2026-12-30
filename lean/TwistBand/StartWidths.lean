-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem start_widths (h : Prepared L Ω V A R Z α M B S e) :
    let d := S^2*e/16
    let r := S*Real.sqrt e/16
    0 < d ∧ 4*d < S/4 ∧ d < r ∧ r+d < S/4-2*d ∧ r ≤ S/4 ∧
      (S*Real.sqrt e)^2/16 = d := by
  dsimp only
  have hS := h.hs
  have he := h.he
  have he64 : e ≤ 1/64 := by
    calc
      e = 1 * e := (one_mul e).symm
      _ ≤ B * e := mul_le_mul_of_nonneg_right h.hb he.le
      _ ≤ 1/64 := h.fit
  have hsqrt : Real.sqrt e ≤ 1/8 := by
    linarith only [he64, Real.sq_sqrt he.le,
      sq_nonneg (Real.sqrt e - 1/8)]
  have hspos : 0 < S * Real.sqrt e :=
    mul_pos hS (Real.sqrt_pos.2 he)
  have hsle : S * Real.sqrt e ≤ S/8 := by
    linarith only [mul_le_mul_of_nonneg_left hsqrt hS.le]
  have hslt : S * Real.sqrt e < 1 := by
    linarith only [hsle, h.hs1]
  have hsq : (S * Real.sqrt e)^2/16 = S^2*e/16 := by
    rw [mul_pow, Real.sq_sqrt he.le]
  have hdr : S^2*e/16 < S * Real.sqrt e/16 := by
    rw [← hsq]
    linarith only [mul_lt_mul_of_pos_left hslt hspos]
  refine ⟨by positivity, ?_, hdr, ?_, ?_, hsq⟩ <;>
    linarith only [hdr, hsle, hS]

end Origin

end TwistBand
