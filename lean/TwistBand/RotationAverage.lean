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

private lemma rotation_average_bound {a : ℝ → ℝ} (hc : Continuous a)
    (hp : Function.Periodic a period) :
    ∃ B : ℝ, ∀ x, a x ≤ B := by
  have hcompact : IsCompact (a '' Icc (0 : ℝ) period) :=
    isCompact_Icc.image hc
  obtain ⟨B, hB⟩ := hcompact.bddAbove
  refine ⟨B, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have h₁ : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ period_pos).mp (Int.floor_le (x / period))
  have h₂ : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one (x / period))
  have hx : x - (n : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor
    · exact sub_nonneg.mpr h₁
    · linarith
  have heq := hp.zsmul n (x - (n : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at heq
  apply hB
  exact ⟨x - (n : ℝ) * period, hx, heq.symm⟩

private lemma rotation_average_inv_pos {a : ℝ → ℝ} (hc : Continuous a)
    (ha : ∀ x, 0 < a x) {B : ℝ} (hB : ∀ x, a x ≤ B) :
    0 < ∫ x in (0 : ℝ)..period, (a x)⁻¹ := by
  have hBpos : 0 < B := (ha 0).trans_le (hB 0)
  have hg : Continuous (fun x => (a x)⁻¹) :=
    hc.inv₀ (fun x => (ha x).ne')
  have hconst : Continuous (fun _ : ℝ => B⁻¹) := continuous_const
  calc
    0 < ∫ _x in (0 : ℝ)..period, B⁻¹ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_pos period_pos (inv_pos.mpr hBpos)
    _ ≤ ∫ x in (0 : ℝ)..period, (a x)⁻¹ := by
      apply intervalIntegral.integral_mono_on period_pos.le
        (hconst.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      intro x _
      simpa only [one_div] using one_div_le_one_div_of_le (ha x) (hB x)

open Cutoff in
theorem normalize_trace {a : ℝ → ℝ} (hc : Continuous a) (hp : Function.Periodic a period)
    (ha : ∀ x, 0 < a x) :
    ∃ C B : ℝ, 0 < B ∧ ∃ f : ℝ → ℝ, admissibleInput f ∧
      (∫ x in (0:ℝ)..period, f x) = 0 ∧
      ∀ x, a x ≤ B ∧ a x * (1 + f x) = C := by
  obtain ⟨B, hB⟩ := rotation_average_bound hc hp
  have hBpos : 0 < B := (ha 0).trans_le (hB 0)
  let g : ℝ → ℝ := fun x => (a x)⁻¹
  have hg : Continuous g := hc.inv₀ (fun x => (ha x).ne')
  have hI : 0 < ∫ x in (0 : ℝ)..period, g x :=
    rotation_average_inv_pos hc ha hB
  let C : ℝ := period / (∫ x in (0 : ℝ)..period, g x)
  let f : ℝ → ℝ := fun x => C * g x - 1
  have hcg : Continuous (fun x => C * g x) := continuous_const.mul hg
  have hone : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  refine ⟨C, B, hBpos, f, ⟨hcg.sub hone, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [f, g, hp x]
  · change (∫ x in (0 : ℝ)..period, C * g x - 1) = 0
    rw [intervalIntegral.integral_sub (hcg.intervalIntegrable _ _)
      (hone.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact sub_eq_zero.mpr (div_mul_cancel₀ period hI.ne')
  · intro x
    refine ⟨hB x, ?_⟩
    change a x * (1 + (C * (a x)⁻¹ - 1)) = C
    rw [add_comm (1 : ℝ), sub_add_cancel, mul_left_comm,
      mul_inv_cancel₀ (ha x).ne', mul_one]

end Joint

end TwistBand
