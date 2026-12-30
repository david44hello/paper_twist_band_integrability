-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.Extension
public import TwistBand.EulerMean
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division

theorem advance_radius {r r' s k e b : ℝ} {V W : Fn} {u : ℝ → ℝ}
    (hr : r' ≤ r) (hs : s ≤ 1) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hv : Fixed.near u r b V) (hc : Changes r' s e k V W) :
    Fixed.near u r' (b + k*e) W := by
  intro z hz
  have hz' : z ∈ strip r := le_trans (show |z.im| ≤ r' from hz) hr
  obtain ⟨hval, hslope⟩ := hv z hz'
  have hsmall : k*s*e ≤ k*e :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk hs) he
  have htri (x y t : ℂ) (hxy : ‖x - y‖ ≤ k*e) (hyt : ‖y - t‖ ≤ b) :
      ‖x - t‖ ≤ b + k*e := by
    calc
      ‖x - t‖ = ‖(x - y) + (y - t)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - t‖ := norm_add_le _ _
      _ ≤ k*e + b := add_le_add hxy hyt
      _ = b + k*e := add_comm _ _
  exact ⟨htri _ _ _ ((hc.value z hz).trans hsmall) hval,
    htri _ _ _ (hc.slope z hz) hslope⟩

theorem pair_enlarge {L : ComplexPlane → ℂ} {V A R : Fn} {r r' α s e e' : ℝ}
    (h : Fixed.Pair L α r s e V A R) (hr : r' ≤ r)
    (hs : 0 < s) (he : 0 ≤ e) (he' : e ≤ e') :
    Fixed.Pair L α r' s e' V A R := by
  have hsub : strip r' ⊆ strip r := by
    intro z hz
    exact le_trans (show |z.im| ≤ r' from hz) hr
  have hpow (n p : ℕ) : (s^n*e)^p ≤ (s^n*e')^p := by
    have hn : 0 ≤ s^n := pow_nonneg hs.le n
    exact pow_le_pow_left₀ (mul_nonneg hn he)
      (mul_le_mul_of_nonneg_left he' hn) p
  refine {
    lift := {
      an := fun z hz => h.lift.an z (hsub hz)
      period_eq := h.lift.period_eq
      real := fun z hz => h.lift.real z (hsub hz)
    }
    flux := strip_restrict hr h.flux
    residue := strip_restrict hr h.residue
    zero := h.zero
    eqn := fun z hz => h.eqn z (hsub hz)
    boundA := ?_
    boundR := ?_
  }
  · intro v hv
    exact (h.boundA v (hv.trans hr)).trans (hpow 2 2)
  · intro v hv
    exact (h.boundR v (hv.trans hr)).trans (hpow 3 1)

end TwistBand
