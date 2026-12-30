-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.ControlRow
public import TwistBand.PhaseMismatch
public import TwistBand.PhaseAR

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem row_of_sup {f : Fn} {r b : ℝ} (hv : |v| ≤ r) (hb : 0 ≤ b)
    (hf : ∀ y ∈ strip r, ‖f y‖ ≤ b) : LTwo (horizontalRow v) f b := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hn : ‖(b : ℂ)‖ = b := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  have hc : LTwo (horizontalRow v) (fun _ => (b : ℂ)) b := by
    obtain ⟨hi, heq⟩ :=
      horizontal_identity (f := fun _ => (b : ℂ)) continuousOn_const hv 1
    simp only [pow_one, hn] at hi heq
    refine ⟨hb, fun _ => b, hi, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => ⟨hb, by rw [hn, sq]⟩
    · rw [heq]
      simp only [rowPower, hn, pow_one, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      exact le_of_eq ((div_eq_iff hp.ne').2 (mul_comm _ _))
  apply hc.mono
  filter_upwards [horizontal_support hv] with y hy
  simpa only [hn] using hf y hy

end Origin

end TwistBand
