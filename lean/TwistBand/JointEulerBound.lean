-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.UniformRemainder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma field_section_analytic {α r d : ℝ} {F : Trial} {t : ℂ}
    (hf : Field α r d F) (ht : ‖t - (α : ℂ)‖ ≤ d) :
    AnalyticOnNhd ℂ (sectionAt F t) (strip r) := by
  intro y hy
  let ι : ℂ → ComplexPlane := fun z => (z, t)
  have hι : AnalyticAt ℂ ι y := by
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z, t)) Set.univ := by
      fun_prop
    exact hd.analyticAt Filter.univ_mem
  have hF : AnalyticAt ℂ (Function.uncurry F) (ι y) :=
    hf.analytic (y, t) ⟨hy, ht⟩
  change AnalyticAt ℂ ((Function.uncurry F) ∘ ι) y
  exact hF.comp hι

theorem errors_small {L : ComplexPlane → ℂ} {α r d s e a : ℝ} {V A R : Trial}
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 < s) (he : 0 ≤ e)
    (hp : Errors L α (r+a) d s e V A R) :
    small L α r d ((20*s^2+10*s^3)/a*e) V := by
  intro z hz hshift
  have hy : |z.1.im| ≤ r := hz.1
  have ht : ‖z.2 - (α : ℂ)‖ ≤ d := hz.2
  have hra : r ≤ r + a := le_add_of_nonneg_right ha.le
  have hym : z.1 - z.2 ∈ strip r := by
    change |(z.1 - z.2).im| ≤ r
    rw [Complex.sub_im, ← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    simpa only [Real.norm_eq_abs] using hshift
  have hAn : AnalyticOnNhd ℂ (sectionAt A z.2) (strip (r+a)) :=
    field_section_analytic hp.flux ht
  have hRn : AnalyticOnNhd ℂ (sectionAt R z.2) (strip (r+a)) :=
    field_section_analytic hp.residue ht
  have hA1 : rowBound 1 (sectionAt A z.2) (r+a) (s^2*e) :=
    axis_row_one_of_two hAn (mul_nonneg (pow_nonneg hs.le 2) he)
      (hp.sizeA z.2 ht)
  have hA : supBound (sectionAt A z.2) r (10 * (s^2*e) / a) :=
    complex_row_to_sup ha ha1 ⟨hAn, hp.flux.per z.2 ht⟩ hA1
  have hR : supBound (sectionAt R z.2) r (10 * (s^3*e) / a) :=
    complex_row_to_sup ha ha1 ⟨hRn, hp.residue.per z.2 ht⟩
      (hp.sizeR z.2 ht)
  have hback : ‖backward (sectionAt A z.2) z.2 z.1‖ ≤
      10 * (s^2*e) / a + 10 * (s^2*e) / a := by
    unfold backward
    exact (norm_sub_le _ _).trans (add_le_add (hA z.1 hy) (hA _ hym))
  rw [hp.eqn z ⟨hy.trans hra, ht⟩ (hshift.trans hra)]
  calc
    ‖backward (sectionAt A z.2) z.2 z.1 + R z.1 z.2‖
        ≤ ‖backward (sectionAt A z.2) z.2 z.1‖ + ‖R z.1 z.2‖ :=
      norm_add_le _ _
    _ ≤ (10 * (s^2*e) / a + 10 * (s^2*e) / a) + 10 * (s^3*e) / a :=
      add_le_add hback (hR z.1 hy)
    _ = (20*s^2+10*s^3)/a*e := by ring

end Joint

end TwistBand
