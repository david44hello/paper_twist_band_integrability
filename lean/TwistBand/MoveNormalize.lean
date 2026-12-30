-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestL2Add
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
theorem row_mass {f : Fn} {p : ℕ} (hc : ContinuousOn f (strip r)) (h : supBound f r b) :
    rowBound p f r b := by
  intro v hv
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  have hmem (x : ℝ) : (x : ℂ) + (v : ℂ) * Complex.I ∈ strip r := by
    simpa [strip] using hv
  have hline : Continuous (fun x : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hf : Continuous (fun x : ℝ => f ((x : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [← continuousOn_univ]
    exact hc.comp hline.continuousOn (fun x _ => hmem x)
  unfold rowPower
  apply (div_le_iff₀ hp).2
  calc
    (∫ x in (0 : ℝ)..period, ‖f ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ p)
        ≤ ∫ _x in (0 : ℝ)..period, b ^ p := by
          refine intervalIntegral.integral_mono_on hp.le
            ((hf.norm.pow p).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) ?_
          intro x _
          exact pow_le_pow_left₀ (norm_nonneg _) (h _ (hmem x)) p
    _ = b ^ p * period := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

end Joint

end TwistBand
