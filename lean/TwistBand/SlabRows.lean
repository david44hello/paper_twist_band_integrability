-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SlabInput
public import TwistBand.SlabDistances
public import TwistBand.SlabDominance
public import TwistBand.SlabAR
public import TwistBand.SlabDg
public import TwistBand.SlabCoefficient

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Slab
open Division Phase

theorem row_inputs {p : Phase.Step} {Ω : Set ComplexPlane} {r a s e M k v : ℝ}
    (h : Data p Ω r a s e M k) (hv : |v| ≤ r)
    (hD : LTwo (horizontalRow v) p.D (k*s^2*e) ∧
      LTwo (horizontalRow v) (back p.t p.D) (k*s^2*e) ∧
      LTwo (horizontalRow v) (back p.t (deriv p.D)) ((4*k*s/a)*s*e))
    (hA : LTwo (horizontalRow v) (p.A ∘ p.g) (4*s^2*e) ∧
      LTwo (horizontalRow v) (back p.t (p.A ∘ p.g)) (4*s^2*e))
    (hsl : ∃ H : PhaseFn, LTwo (horizontalRow v) H ((4*s/a)*s*e) ∧
      ∀ᵐ y ∂(horizontalRow v), ‖p.mismatch p.A y‖ ≤ ‖H y‖*‖back p.t p.D y‖)
    (ht : ∀ y ∈ strip r, ‖p.forwardRem y‖ ≤ (M^3/a)*‖p.D y‖^2 ∧
      ‖p.backwardRem y‖ ≤ (M^3/a)*‖back p.t p.D y‖^2) :
    Phase.Step.RowInputs p (horizontalRow v) s e (cost M k s a) := by
  let C := cost M k s a
  obtain ⟨hc,hk1,hk2,_,ht3,h4,hk4⟩ := factors h.hm h.hk h.ha h.ha1
  have ha := h.ha
  have hs := h.hs
  have he := h.he
  have hk := h.hk
  have hM := h.hm
  have hM0 := zero_le_one.trans hM
  have hC : 0 ≤ C := by unfold C; linarith
  have hkC : k ≤ C := by unfold C; linarith
  have hcost : 4+M*k ≤ C := by
    have hh : 1 ≤ s/a := (one_le_div ha).mpr h.ha1
    have hmk := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*M*k)
    unfold C
    linarith [one_le_mul_of_one_le_of_one_le hM hk]
  have hslope : 4*s/a ≤ C := by
    refine le_trans ?_ hk1
    apply div_le_div_of_nonneg_right _ ha.le
    nlinarith [mul_le_mul_of_nonneg_right hk hs.le]
  have hj : 4*s^2*e + M*(k*s^2*e) ≤ C*s^2*e := by
    rw [show 4*s^2*e + M*(k*s^2*e) = (4+M*k)*s^2*e by ring]
    gcongr
  have hds : k*s^2*e ≤ C*s^2*e := by gcongr
  obtain ⟨hchange,hchangeR⟩ := ar_change h hv
  obtain ⟨H,hH,hmm⟩ := hsl
  have hR := row_one_of_bound h.rest.1.continuousOn
    (show |v| ≤ r+6*a by linarith) h.sizeR
  have mem (y : ℂ) (hy : y ∈ strip r) := distances h y hy
  have hcoef (y : ℂ) (hy : y ∈ strip r) := coefficient_bounds h y hy
    (mem y hy).2.1 (mem y hy).2.2.1
  refine ⟨hs,he.le,hC,?_,?_,hD.1.weaken hds,hD.2.1.weaken hds,
    hD.2.2.weaken (by gcongr),?_,?_,hR.weaken ?_,hchange.weaken (by gcongr),?_,
    hchangeR.weaken (by gcongr),?_,?_,⟨H,hH.weaken ?_,hmm⟩,?_⟩
  · filter_upwards [horizontal_support hv] with y hy
    exact (dg h y hy).1.trans (by linarith)
  · filter_upwards [horizontal_support hv] with y hy
    apply (dg h y hy).2.trans
    apply mul_le_mul_of_nonneg_right _ he.le
    exact le_trans (div_le_div_of_nonneg_right (by nlinarith) ha.le) hk1
  · refine (Phase.Step.J_bound (p:=p) hA.1 hD.1 hM0 ?_).weaken hj
    filter_upwards [horizontal_support hv] with y hy
    exact h.coef.2 (p.g y) (le_trans (mem y hy).2.1 (show r+a ≤ r+6*a by linarith))
  · refine (Phase.Step.J_back_bound (p:=p) hA.2 hD.2.1 hM0 ?_).weaken hj
    filter_upwards [horizontal_support hv] with y hy
    exact h.coef.2 (p.g (y-p.t)) (le_trans (mem y hy).2.2.1 (show r+2*a ≤ r+6*a by linarith))
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by linarith)) he.le
  · filter_upwards [horizontal_support hv] with y hy
    exact (hcoef y hy).1.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ M*k*(s/a) by positivity]) he.le)
  · filter_upwards [horizontal_support hv] with y hy
    exact (ht y hy).1.trans (mul_le_mul_of_nonneg_right ht3 (sq_nonneg _))
  · filter_upwards [horizontal_support hv] with y hy
    exact (ht y hy).2.trans (mul_le_mul_of_nonneg_right ht3 (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hslope hs.le) he.le
  · filter_upwards [horizontal_support hv] with y hy
    have hmc : M/a ≤ cost M k s a /s :=
      (div_le_div_of_nonneg_right (le_self_pow₀ hM (by decide : (3:ℕ) ≠ 0)) ha.le).trans ht3
    exact (hcoef y hy).2.trans (mul_le_mul_of_nonneg_right hmc (norm_nonneg _))

end Slab

end TwistBand
