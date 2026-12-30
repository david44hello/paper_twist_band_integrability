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
theorem charges_nonneg (hM : 1 ≤ M) (hl : 1 ≤ l) (hk : 1 ≤ k)
    (hc : c = phaseCost M l k) (hh : h = output l K) (hB : B = normalized M h)
    (hx : x = square c) (hb : b = cubic c) (hg : g = flux M k)
    (hi : i = first K b) (hz : z = compared M l K x b g) (hj : j = second K B z) :
    0 ≤ x ∧ 0 ≤ b ∧ 0 ≤ g ∧ 0 ≤ h ∧ 0 ≤ B ∧ 0 ≤ i ∧ 0 ≤ z ∧ 0 ≤ j := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hl0 : 0 ≤ l := le_trans zero_le_one hl
  have hk0 : 0 ≤ k := le_trans zero_le_one hk
  have hC : 0 ≤ c := by
    rw [hc]
    unfold phaseCost
    positivity
  have hx0 : 0 ≤ x := by
    rw [hx]
    unfold square
    positivity
  have hb0 : 0 ≤ b := by
    rw [hb]
    unfold cubic
    positivity
  have hg0 : 0 ≤ g := by
    rw [hg]
    unfold flux
    positivity
  have hh0 : 0 ≤ h := by
    rw [hh]
    unfold output
    positivity
  have hB0 : 0 ≤ B := by
    rw [hB]
    unfold normalized
    positivity
  have hi0 : 0 ≤ i := by
    rw [hi]
    unfold first poles
    positivity
  have hz0 : 0 ≤ z := by
    rw [hz]
    unfold compared divisor
    positivity
  have hj0 : 0 ≤ j := by
    rw [hj]
    unfold second poles
    positivity
  exact ⟨hx0, hb0, hg0, hh0, hB0, hi0, hz0, hj0⟩

end Joint.Charges

end TwistBand
