-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Trial
public import TwistBand.FixedWidth
public import TwistBand.HorizontalRows

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Division

theorem analytic_real_solution 
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {α r M : ℝ} {V : Fn}
    (hr : 0 < r) (hm : 1 ≤ M) (hV : LiftOn r V) (hb : Bounds L Ω α r M V)
    (he : ∀ x : ℝ, euler L V α x = 0) : ∃ v : ℝ → ℝ, (∀ y, ((v y : ℂ),(v (y+α) : ℂ)) ∈ Ω) ∧
    (∀ y, L₁ L (v y) (v (y+α)) + L₂ L (v (y-α)) (v y) = 0) ∧
    AnalyticOnNhd ℝ v univ ∧ Lift v ∧ ∀ y, 0 < deriv v y := by
  have haxis (x : ℝ) : (x : ℂ) ∈ strip r := by
    change |(x : ℂ).im| ≤ r
    simpa using hr.le
  have hM : 0 < M⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have hreal (x : ℝ) : (Row.trace V x : ℂ) = V (x : ℂ) := by
    have h := congrArg Complex.im (hV.real (x : ℂ) (haxis x))
    simp only [Complex.conj_ofReal, Complex.conj_im] at h
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      linarith only [h]
  have hpos (x : ℝ) : 0 < (deriv V (x : ℂ)).re :=
    lt_of_lt_of_le hM (hb.speed (x : ℂ) (haxis x)).1
  refine ⟨Row.trace V, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hreal y, hreal (y + α)]
    exact (hb.neighbor (y : ℂ) (haxis y) ((y + α : ℝ) : ℂ) (haxis (y + α))
      (by
        rw [Complex.ofReal_add, sub_self, norm_zero]
        exact hM.le)).1
  · intro y
    have hne : deriv V (y : ℂ) ≠ 0 := by
      intro hz
      simpa [hz] using hpos y
    have hy := he y
    unfold euler at hy
    simp only [hreal, Complex.ofReal_add, Complex.ofReal_sub]
    exact (mul_eq_zero.mp hy).resolve_left hne
  · intro y _
    have hi : AnalyticAt ℝ Complex.ofReal y := by
      apply Complex.ofRealCLM.analyticAt
    have ha : AnalyticAt ℝ V (y : ℂ) := by
      apply (hV.an (y : ℂ) (haxis y)).restrictScalars
    have ho : AnalyticAt ℝ Complex.re (V (y : ℂ)) := by
      apply Complex.reCLM.analyticAt
    have hc : AnalyticAt ℝ (Complex.re ∘ V) (y : ℂ) := ho.comp ha
    exact hc.comp hi
  · intro y
    change (V ((y + period : ℝ) : ℂ)).re = (V (y : ℂ)).re + period
    rw [Complex.ofReal_add, hV.period_eq, Complex.add_re, Complex.ofReal_re]
  · intro y
    have hd : HasDerivAt (Row.trace V) (deriv V (y : ℂ)).re y :=
      (hV.an (y : ℂ) (haxis y)).differentiableAt.hasDerivAt.real_of_complex
    rw [hd.deriv]
    exact hpos y

end TwistBand
