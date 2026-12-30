-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem symbol_laws (n : ℤ) (t : ℂ) :
    m n t = -delta (-n) t ∧ HasDerivAt (m n) (Complex.I*n*wave n (-t)) t ∧
      (m n t = 0 → HasDerivAt (m n) (Complex.I*n) t) := by
  have hneg : wave (-n) t = wave n (-t) := by
    simp only [wave, Complex.ofReal_neg, mul_neg, neg_mul]
  have hlin :
      HasDerivAt (fun z : ℂ => Complex.I * ((n : ℝ) : ℂ) * (-z))
        (Complex.I * ((n : ℝ) : ℂ) * (-1)) t :=
    (hasDerivAt_id' t).neg.const_mul _
  have hd : HasDerivAt (m n) (Complex.I*n*wave n (-t)) t := by
    have heq : Complex.I * (n : ℂ) * wave n (-t) =
        0 - wave n (-t) * (Complex.I * ((n : ℝ) : ℂ) * (-1)) := by
      rw [Complex.ofReal_intCast]
      ring
    rw [heq]
    exact (hasDerivAt_const t (1 : ℂ)).sub hlin.cexp
  refine ⟨?_, hd, ?_⟩
  · rw [m, delta, Int.cast_neg, hneg, neg_sub]
  · intro hz
    unfold m at hz
    have hw : wave n (-t) = 1 := (sub_eq_zero.mp hz).symm
    rw [hw, mul_one] at hd
    exact hd

end Testing

end TwistBand
