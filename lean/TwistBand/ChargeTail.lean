-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem tail_translate (hQ : 0 < Q) (hs : s = 1/(Q:ℝ))
    (ht : Real.exp (-η*(K:ℝ)) ≤ e) :
    Real.exp (-(η*s)*((K*Q:ℕ):ℝ)) ≤ e ∧ η/(Q:ℝ)^2 = η*s^2 := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  subst s
  constructor
  · have harg : -(η * (1 / (Q : ℝ))) * ((K : ℝ) * (Q : ℝ)) =
        -η * (K : ℝ) := by
      field_simp <;> ring
    rw [Nat.cast_mul, harg]
    exact ht
  · field_simp <;> ring

end Joint.Charges

end TwistBand
