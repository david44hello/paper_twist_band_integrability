-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.RowLoss

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Phase Division

private theorem horizontal_im (v : ℝ) :
    ∀ᵐ z ∂(horizontalRow v), z.im = v := by
  have hm : Measurable (fun x : ℝ => (x : ℂ) + (v : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.add continuous_const).measurable
  have hs : MeasurableSet {z : ℂ | z.im = v} :=
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet
  unfold horizontalRow
  rw [ae_map_iff hm.aemeasurable hs]
  exact Eventually.of_forall fun x => by simp

theorem horizontal_identity {f : Fn} {r v : ℝ} (hc : ContinuousOn f (strip r)) (hv : |v| ≤ r)
    (p : ℕ) :
    MeasureTheory.Integrable (fun z => ‖f z‖ ^ p) (horizontalRow v) ∧
    (∫ z, ‖f z‖^p ∂(horizontalRow v)) = rowPower p f v := by
  let L : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hL : Continuous L :=
    Complex.continuous_ofReal.add continuous_const
  have hfc : Continuous (f ∘ L) := by
    rw [← continuousOn_univ]
    apply hc.comp hL.continuousOn
    intro x _
    simpa [L, strip] using hv
  have hpow : Continuous (fun x : ℝ => ‖f (L x)‖ ^ p) :=
    hfc.norm.pow p
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖f z‖ ^ p)
      (horizontalRow v) := by
    have hg : Continuous (fun z : ℂ => ‖f (L z.re)‖ ^ p) :=
      hpow.comp Complex.continuous_re
    refine hg.aestronglyMeasurable.congr ?_
    filter_upwards [horizontal_im v] with z hz
    have he : L z.re = z := by
      change (z.re : ℂ) + (v : ℂ) * Complex.I = z
      rw [← hz, Complex.re_add_im]
    simp only [he]
  have hp : 0 < period := by
    unfold period
    positivity
  have hfin : (ENNReal.ofReal period)⁻¹ ≠ ⊤ := by
    simp [hp]
  unfold horizontalRow at hmeas ⊢
  constructor
  · apply (integrable_map_measure hmeas hL.measurable.aemeasurable).mpr
    have hi : MeasureTheory.Integrable (fun x : ℝ => ‖f (L x)‖ ^ p)
        (volume.restrict (Icc (0 : ℝ) period)) :=
      hpow.integrableOn_Icc
    exact hi.smul_measure hfin
  · rw [MeasureTheory.integral_map hL.measurable.aemeasurable hmeas,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp.le, smul_eq_mul,
      integral_Icc_eq_integral_Ioc, rowPower,
      intervalIntegral.integral_of_le hp.le, div_eq_mul_inv]
    exact mul_comm _ _

theorem horizontal_support {r v : ℝ} (hv : |v| ≤ r) :
    ∀ᵐ z ∂(horizontalRow v), z ∈ strip r := by
  filter_upwards [horizontal_im v] with z hz
  change |z.im| ≤ r
  rwa [hz]

end TwistBand
