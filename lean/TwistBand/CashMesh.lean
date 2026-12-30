-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Charges
public import TwistBand.DyadicAdd
public import TwistBand.DyadicMul
public import TwistBand.DyadicPow
public import TwistBand.DyadicScalar
public import TwistBand.DyadicParams

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint.Charges
open Division Spectral
open scoped ComplexConjugate
variable {η l s e M k c P h B x b g i j z : ℝ} {q Q K : ℕ}
theorem scale_natural (hQ : 0 < Q) (hs : s = 1/(Q:ℝ))
    (h : (K:ℝ)*s ≤ 1) : K ≤ Q := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rw [hs, ← mul_div_assoc, mul_one, div_le_iff₀ hQr, one_mul] at h
  exact_mod_cast h

end Joint.Charges

end TwistBand
