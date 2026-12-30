-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.CoefficientChanges
public import TwistBand.PhaseJ
public import TwistBand.PhaseMismatch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Fixed
open Phase Division

theorem row_cost_controls {M k η : ℝ} (hm : 1 ≤ M) (hk : 1 ≤ k)
    (he : 0 < η) (he' : η ≤ 1) :
    let K := rowCost M k η
    2 ≤ K ∧ k ≤ K ∧ 4*k/η ≤ K ∧ 4/η ≤ K ∧ M*k/η ≤ K ∧
    2+M*k ≤ K ∧ M^3/η ≤ K ∧ M/η ≤ K := by
  have hm0 := zero_lt_one.trans_le hm
  have hk0 := zero_lt_one.trans_le hk
  have hmk := one_le_mul_of_one_le_of_one_le hm hk
  have hM : M ≤ M^4 := by simpa using pow_le_pow_right₀ hm (show (1:ℕ) ≤ 4 by decide)
  have h3 : M^3 ≤ M^4 := pow_le_pow_right₀ hm (by decide)
  have hK : k ≤ k^2 := by nlinarith
  have hE : η^2 ≤ 1 := by nlinarith
  let x := M^4*k^2
  have hm1 := one_le_pow₀ hm (n := 4)
  have hk1 := one_le_pow₀ hk (n := 2)
  have hu : M^4 ≤ x := le_mul_of_one_le_right (by positivity) hk1
  have hv : k^2 ≤ x := le_mul_of_one_le_left (by positivity) hm1
  have hz : 1 ≤ x := hm1.trans hu
  have hp : M*k ≤ x := mul_le_mul hM hK hk0.le (by positivity)
  have hl : 100*x ≤ rowCost M k η := by
    unfold rowCost
    rw [le_div_iff₀ (by positivity), mul_assoc 100 (M^4)]
    change (100*x)*η^2 ≤ 100*x
    exact mul_le_of_le_one_right (show 0 ≤ 100*x by linarith) hE
  have hhigh : 100*x/η ≤ rowCost M k η := by
    unfold rowCost
    rw [div_le_div_iff₀ he (by positivity), mul_assoc 100 (M^4)]
    change 100*x*η^2 ≤ 100*x*η
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  dsimp only
  refine ⟨by linarith,by linarith,?_,?_,?_,by linarith,?_,?_⟩
  all_goals exact (div_le_div_of_nonneg_right (by linarith) he.le).trans hhigh

theorem build_rows {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
    {α r s η M k e v : ℝ} {V A R w : Fn}
    (h : Prepared L Ω α r s η M k e V A R w) (hv : |v| ≤ r+η*s)
    (ha : AnalyticOnNhd ℂ (coeff L V α) (strip (r+4*(η*s))))
    (ht : let p := make L α V A R w
          ∀ z ∈ strip (r+η*s), ‖p.forwardRem z‖ ≤ M^3/(η*s)*‖p.D z‖^2 ∧
            ‖p.backwardRem z‖ ≤ M^3/(η*s)*‖back p.t p.D z‖^2) :
    Step.RowInputs (make L α V A R w) (horizontalRow v) s e (rowCost M k η) := by
  let p := make L α V A R w
  let K := rowCost M k η
  have hs := h.hs
  have he := h.he
  have hη := h.hη
  have hk := h.hk
  have hm := h.hM
  obtain ⟨k2,kk,k4,ki,km,kj,k3,ka⟩ := row_cost_controls hm hk hη h.hη1
  have hK : 1 ≤ K := by exact le_trans (by norm_num) k2
  have k' : k/η ≤ K := (div_le_div_of_nonneg_right (by linarith : k ≤ 4*k) hη.le).trans k4
  obtain ⟨hd,hm',hd'⟩ := d_bounds h hv
  obtain ⟨hA,_,hR⟩ := ar_changes h hv
  have hpt := elementary_phase_bounds h ha
  obtain ⟨hj,hj'⟩ := combined_flux_bound h hv (fun y hy => (hpt y hy).2.2.2.2)
  obtain ⟨H,hH,hmis⟩ := mismatch_control h hv
  have hν := horizontal_support hv
  have hv' : |v| ≤ r+4*(η*s) := by nlinarith
  have hr := row_one_of_bound h.hp.residue.1.continuousOn hv' h.hp.boundR
  have h3' : M^3 / (η*s) ≤ K / s := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right k3 hs.le
  have hα : M / (η*s) ≤ K / s := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ka hs.le
  refine ⟨hs,he.le,zero_le_one.trans hK,?_,?_,hd.weaken ?_,hm'.weaken ?_,hd'.weaken ?_,
    hj.weaken ?_,hj'.weaken ?_,hr.weaken ?_,hA.weaken ?_,?_,hR.weaken ?_,?_,?_,
    ⟨H,hH.weaken ?_,hmis⟩,?_⟩
  · exact hν.mono fun y hy => (hpt y hy).1.trans k2
  · exact hν.mono fun y hy => (hpt y hy).2.1.trans (mul_le_mul_of_nonneg_right k' he.le)
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hK (show 0 ≤ s^3*e by positivity)
  · gcongr
  · exact hν.mono fun y hy => (hpt y hy).2.2.1.trans (mul_le_mul_of_nonneg_right km he.le)
  · gcongr
  · exact hν.mono fun y hy => (ht y hy).1.trans (mul_le_mul_of_nonneg_right h3' (sq_nonneg _))
  · exact hν.mono fun y hy => (ht y hy).2.trans (mul_le_mul_of_nonneg_right h3' (sq_nonneg _))
  · gcongr
  · exact hν.mono fun y hy => (hpt y hy).2.2.2.1.trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))

end Fixed

end TwistBand
