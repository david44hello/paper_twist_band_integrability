-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}

private lemma mean_re_lower_of_continuous {f : Fn} {c : ℝ}
    (hf : Continuous (fun x : ℝ => f (x : ℂ)))
    (hb : ∀ x : ℝ, c ≤ (f (x : ℂ)).re) :
    c ≤ (Phase.phaseMean f).re := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hi : IntervalIntegrable (fun x : ℝ => f (x : ℂ)) volume 0 period :=
    hf.intervalIntegrable _ _
  have hmap :
      (∫ x in (0 : ℝ)..period, f (x : ℂ)).re =
        ∫ x in (0 : ℝ)..period, (f (x : ℂ)).re := by
    rw [intervalIntegral.integral_of_le hp.le,
      intervalIntegral.integral_of_le hp.le]
    exact (Complex.reCLM.integral_comp_comm hi.1).symm
  have hmean :
      (Phase.phaseMean f).re =
        (∫ x in (0 : ℝ)..period, f (x : ℂ)).re / period := by
    simp only [Phase.phaseMean, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero] <;> ring
  rw [hmean, hmap, le_div_iff₀ hp]
  calc
    c * period = ∫ _x in (0 : ℝ)..period, c := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in (0 : ℝ)..period, (f (x : ℂ)).re := by
      apply intervalIntegral.integral_mono_on hp.le
      · exact continuous_const.intervalIntegrable _ _
      · exact (Complex.continuous_re.comp hf).intervalIntegrable _ _
      · intro x _
        exact hb x

theorem reciprocal_lower (hr : 0 ≤ r) (hM : 1 ≤ M)
    (ha : Joint.Field α r d a) (hh : good α r d M a) (ht : ‖t-(α:ℂ)‖ ≤ d) :
    M⁻¹ ≤ (Phase.phaseMean ((1:Fn)/(sectionAt a t))).re := by
  have hgood (x : ℝ) : GoodValue M⁻¹ M (sectionAt a t (x : ℂ)) := by
    exact hh ((x : ℂ), t) ⟨by simpa using hr, ht⟩
  have hpos : 0 < M⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  have hne (x : ℝ) : sectionAt a t (x : ℂ) ≠ 0 := by
    have hx : 0 < (sectionAt a t (x : ℂ)).re :=
      lt_of_lt_of_le hpos (hgood x).1
    intro he
    rw [he, Complex.zero_re] at hx
    exact (lt_irrefl _ hx)
  have hc : Continuous (fun x : ℝ => sectionAt a t (x : ℂ)) := by
    have hrow := continuous_row_parseval (Projected.slice_analytic ha ht)
      (v := 0) (by simpa using hr)
    unfold Spectral.row at hrow
    simpa using hrow
  apply mean_re_lower_of_continuous
  · have heq :
        (fun x : ℝ => ((1 : Fn) / sectionAt a t) (x : ℂ)) =
          (fun x : ℝ => sectionAt a t (x : ℂ))⁻¹ := by
      funext x
      simp only [Pi.div_apply, Pi.one_apply, Pi.inv_apply, one_div]
    rw [heq]
    exact hc.inv₀ hne
  · intro x
    simpa only [Pi.div_apply, Pi.one_apply, one_div] using (hgood x).2.2.1

end Normalize

end TwistBand
