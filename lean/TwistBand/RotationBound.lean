-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.WaveDerivative
public import TwistBand.Project
public import TwistBand.DivisionShift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem polynomial_bound {Z : Fn} (ha : AnalyticOnNhd ℂ Z univ)
    (hp : Function.Periodic Z (period:ℂ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ strip 1, ‖Z z‖ ≤ B ∧ ‖deriv Z z‖ ≤ B := by
  have hZ : Continuous Z := by
    exact continuous_iff_continuousAt.mpr fun z =>
      (ha z (mem_univ z)).continuousAt
  have hdZ : Continuous (deriv Z) := by
    exact continuous_iff_continuousAt.mpr fun z =>
      (ha z (mem_univ z)).deriv.continuousAt
  have hshift : Phase.shift (period : ℂ) Z = Z := by
    funext z
    exact hp z
  have hdp : Function.Periodic (deriv Z) (period : ℂ) := by
    intro z
    have hd := Phase.hasDerivAt_shift (period : ℂ) Z z
      (ha (z + (period : ℂ)) (mem_univ _)).differentiableAt
    rw [hshift] at hd
    exact hd.deriv.symm
  let F : ℂ → ℝ := fun z => max ‖Z z‖ ‖deriv Z z‖
  have hF : Continuous F := hZ.norm.max hdZ.norm
  have hFp : Function.Periodic F (period : ℂ) := by
    intro z
    simp only [F, hp z, hdp z]
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) period ×ˢ Icc (-1 : ℝ) 1
  let w : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hw : Continuous w := by
    unfold w
    fun_prop
  obtain ⟨C, hC⟩ := (hK.image (hF.comp hw)).bddAbove
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro z hz
  let n : ℤ := ⌊z.re / period⌋
  let r : ℝ := z.re - (n : ℝ) * period
  have hlo : (n : ℝ) * period ≤ z.re :=
    (le_div_iff₀ period_pos).mp (Int.floor_le (z.re / period))
  have hhi : z.re < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one (z.re / period))
  have hr : (r, z.im) ∈ K := by
    change (0 ≤ r ∧ r ≤ period) ∧ (-1 ≤ z.im ∧ z.im ≤ 1)
    refine ⟨⟨sub_nonneg.mpr hlo, ?_⟩, abs_le.mp hz⟩
    dsimp [r]
    linarith only [hhi]
  have hbound : F (w (r, z.im)) ≤ C :=
    hC ⟨(r, z.im), hr, rfl⟩
  have hn : n • (period : ℂ) = Complex.ofReal ((n : ℝ) * period) := by
    simp [zsmul_eq_mul]
  have hwz : w (r, z.im) + n • (period : ℂ) = z := by
    rw [hn]
    dsimp only [w, r]
    rw [Complex.ofReal_sub, add_right_comm, sub_add_cancel, Complex.re_add_im]
  have hred := hFp.zsmul n (w (r, z.im))
  rw [hwz] at hred
  have htotal : F z ≤ max 1 C := by
    rw [hred]
    exact hbound.trans (le_max_right _ _)
  exact max_le_iff.mp htotal

end Joint

end TwistBand
