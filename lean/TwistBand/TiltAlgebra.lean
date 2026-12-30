-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem defect_bound {D E Ep kp km Kp Km dp dm Rp Rm : ℂ}
    (hM : 1 ≤ M) (hδ : 0 < δ) (hx : 0 ≤ x) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hd : ‖D‖ ≤ 2)
    (hl : ‖E + kp*dp - km*dm‖ ≤ a+2*M*b)
    (he' : ‖Ep-E‖ ≤ e/δ*x) (hkp : ‖Kp-kp‖ ≤ M/δ*x) (hkm : ‖Km-km‖ ≤ M/δ*x)
    (hdp : ‖dp‖ ≤ 2*x) (hdm : ‖dm‖ ≤ 2*x)
    (hrp : ‖Rp‖ ≤ M^3/δ*‖dp‖^2) (hrm : ‖Rm‖ ≤ M^3/δ*‖dm‖^2) :
    ‖D*(Ep+Kp*dp-Km*dm+(Rp+Rm))‖ ≤ defectCost M δ e x a b := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hadd {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ t) :
      ‖u + v‖ ≤ s + t :=
    (norm_add_le u v).trans (add_le_add hu hv)
  have hsub {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ t) :
      ‖u - v‖ ≤ s + t :=
    (norm_sub_le u v).trans (add_le_add hu hv)
  have hmul {u v : ℂ} (hu : ‖u‖ ≤ M/δ*x) (hv : ‖v‖ ≤ 2*x) :
      ‖u*v‖ ≤ M/δ*x*(2*x) := by
    rw [norm_mul]
    exact mul_le_mul hu hv (norm_nonneg _) (by positivity)
  have hrem {u v : ℂ} (hu : ‖u‖ ≤ 2*x) (hv : ‖v‖ ≤ M^3/δ*‖u‖^2) :
      ‖v‖ ≤ M^3/δ*(2*x)^2 := by
    refine hv.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity)
  have hinner :=
    hadd
      (hsub (hadd (hadd hl he') (hmul hkp hdp)) (hmul hkm hdm))
      (hadd (hrem hdp hrp) (hrem hdm hrm))
  rw [norm_mul, show Ep+Kp*dp-Km*dm+(Rp+Rm) =
      (E+kp*dp-km*dm) + (Ep-E) + (Kp-kp)*dp - (Km-km)*dm + (Rp+Rm) by ring]
  refine le_trans (mul_le_mul hd hinner (norm_nonneg _) (by norm_num)) ?_
  unfold defectCost
  exact le_of_eq (by ring)

end Tilt

end TwistBand
