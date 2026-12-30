-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Correct
public import TwistBand.ZeroMeanDivision

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Division

theorem adjust_proved : adjust := by
  intro r b M hr hb a A H ha hh hA he R hR h1 h2
  exact division_zero_correction hr hb a A H ha hh hA he hR h1 h2

theorem choose_correction {Ω : Set ComplexPlane} {V A R : Fn} {L : ComplexPlane → ℂ}
    {α r s e M C η : ℝ} {B : ℕ}
    (hr : 0 < r) (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 0 < s) (he : 0 < e) (hM : 1 ≤ M) (hC : 1 ≤ C)
    (hinv : InversionScale α s C B)
    (hp : Pair L α (r+4*(η*s)) s e V A R)
    (hb : Bounds L Ω α (r+4*(η*s)) M V)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip (r+4*(η*s))))
    (hp' : ∀ z ∈ strip (r+4*(η*s)), coeff L V α (z+period) = coeff L V α z)
    (hs' : ∀ z ∈ strip (r+4*(η*s)), coeff L V α (star z) = star (coeff L V α z)) :
    ∃ w, Correction L α (r+2*(η*s)) s e (factor M * (C*(η⁻¹)^B)^2) V A R w := by
  have hd := mul_pos hη hs
  have hx : r+3*(η*s) < r+4*(η*s) := by linarith
  have hkk : 1 ≤ (η⁻¹)^B := one_le_pow₀ ((one_le_inv₀ hη).mpr hη1)
  apply make_correction adjust_proved hr hd hs he hM (one_le_mul_of_one_le_of_one_le hC hkk)
    (hinv _ _ hη hη1 (by linarith)) (hinv _ _ hη hη1 (by linarith)) hp
    (localize _ (coeff L V α)) (localize_strip hx ha hp' hs')
  · intro z hz
    have hz' := le_trans hz hx.le
    rw [localize_eq _ (show z ∈ strip (r+4*(η*s)) from hz')]
    exact hb.coef _ hz'
  · exact fun _ hz => localize_eq _ (le_trans hz hx.le)

end Fixed

end TwistBand
