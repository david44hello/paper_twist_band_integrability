-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltCompare

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Testing Division Disk

variable {r d α r₀ d₀ r' d' rB dB a δ τ M j h x b g u z : ℝ} {N : ℕ}
    {V H B : Trial} {L : ComplexPlane → ℂ}

/-- The second test uses the shifted balanced quotient on the real
central slice. Translation by half the step leaves the coefficient
modulus unchanged. -/
theorem second_test (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < τ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hg : 0 ≤ g) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hr' : r+δ ≤ r') (hr₀ : r+δ+τ ≤ r₀)
    (hrB : r ≤ rB) (hd' : d ≤ d') (hd₀ : τ+d ≤ d₀) (hdB : d ≤ dB)
    (test : Tests L V α r' d' τ x b g N)
    (hH : Regular α r₀ d₀ (1/2) H)
    (hp : ∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ))
    (hu : bounded α r₀ d₀ (1/2) H h)
    (he : bounded α r₀ d₀ 1 (diff H + Jet.E L V) j)
    (hM : 1 ≤ M)
    (hc : ∀ p ∈ box α rB dB (1/2), GoodValue M⁻¹ M (skew L V p.1 p.2))
    (hm : Middle α rB dB (skew L V) H B u)
    (hz : M*testCharge N τ δ x (b+j) (2*(h+g)) ≤ z) :
    resonantBound B α d r N z := by
  intro n hn i hi v hv
  obtain ⟨q,k,hq,hqN,hcenter,R,c,G,X,Y,E,f,p⟩ :=
    point_for_center test hn (hi.trans hd')
  have hres := center_wave (Finset.mem_erase.mp hn).1 i
  rw [hcenter] at hres hi ⊢
  let a := center q k
  have ha : |a-α| ≤ dB := hi.trans hdB
  have ht' : ‖(a:ℂ)-(α:ℂ)‖ ≤ dB := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ha
  have hmem (y : ℂ) (hy : y ∈ strip r) : (y,(a:ℂ)) ∈ box α rB dB (1/2) :=
    ⟨by simpa using le_trans hy hrB,ht'⟩
  have hcoef (y : ℂ) (hy : y ∈ strip r) : M⁻¹ ≤ (coeffAt L V y a).re := by
    have hy' : y+(a:ℂ)/2 ∈ strip r := by
      simpa [strip,div_eq_mul_inv] using hy
    have hgood := (hc _ (hmem _ hy')).1
    simpa only [skew,coeffAt,add_sub_cancel_right] using hgood
  have hB := (hm.reg.shrink hrB le_rfl).real_slice (by norm_num) ha
  have hper := hm.period_eq _ ht'
  obtain ⟨hm0,hm1,hm2⟩ := pull_center hr hB hper (hm.mean _ ht')
  have heq : ∃ C : ℂ, ∀ y ∈ strip r, skew L V y a * B y a = H y a + C := by
    obtain ⟨C,hC⟩ := hm.eqn _ ht'
    exact ⟨C,fun y hy => hC y (hmem _ hy)⟩
  have hHd := (show |a-α| ≤ d from hi).trans (by linarith : d ≤ d₀)
  have hHa := ((shift_half hH).1.shrink (by linarith : r ≤ r₀) le_rfl).real_slice
    zero_le_one hHd
  have hcost : 0 ≤ testCharge N τ δ x (b+j) (2*(h+g)) := by
    unfold testCharge rowCharge
    positivity
  have hcentered := estimate_center hδ hr ht hx hb hg hh hj hr' hr₀ hq hqN rfl
    (show τ+|a-α| ≤ d₀ by linarith only [hd₀,show |a-α| ≤ d from hi]) p hH hp hu he
  rw [← norm_shifted hr hB hper]
  exact (apply_energy hr hM p (by linarith) ht.le hm1 hm2 hm0 hHa hcoef heq
    hcentered hcost hres hv).trans hz

end Tilt

end TwistBand
