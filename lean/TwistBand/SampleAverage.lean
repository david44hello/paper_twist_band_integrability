-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss
theorem average_over_cycle {q : ℕ} (hq : 0 < q) (t B : ℝ) {v r : ℝ}
    {f : Fn} (hc : ContinuousOn f (strip r)) (hp : Function.Periodic f (period:ℂ))
    (hv : |v| ≤ r)
    (ha : ∀ y ∈ strip r, ∑ j ∈ Finset.range q, ‖f (y+j*(t:ℂ))‖^2 ≤ q*B^2) :
    rowPower 2 f v ≤ B^2 := by
  have hper : 0 < period := by
    unfold period
    positivity
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let z : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hz : ∀ x, z x ∈ strip r := by
    intro x
    simpa [z, strip] using hv
  let g : ℕ → ℝ → ℝ := fun j x =>
    ‖f (z x + (((j : ℝ) * t : ℝ) : ℂ))‖ ^ 2
  have hg : ∀ j, Continuous (g j) := by
    intro j
    have hzj : Continuous (fun x => z x + (((j : ℝ) * t : ℝ) : ℂ)) := by
      unfold z
      fun_prop
    have hmem : ∀ x, z x + (((j : ℝ) * t : ℝ) : ℂ) ∈ strip r := by
      intro x
      simpa [z, strip] using hv
    have hfj : Continuous (fun x => f (z x + (((j : ℝ) * t : ℝ) : ℂ))) :=
      hc.comp_continuous hzj hmem
    simp only [g, pow_two]
    exact hfj.norm.mul hfj.norm
  have hshift (j : ℕ) :
      (∫ x in (0 : ℝ)..period, g j x) / period = rowPower 2 f v := by
    simpa only [rowPower, Phase.back, Complex.ofReal_neg, sub_neg_eq_add, g, z]
      using row_translate hc hp hv 2 (-((j : ℝ) * t))
  have hsum (n : ℕ) :
      Continuous (fun x => ∑ j ∈ Finset.range n, g j x) ∧
      (∫ x in (0 : ℝ)..period, ∑ j ∈ Finset.range n, g j x) / period =
        (n : ℝ) * rowPower 2 f v := by
    induction n with
    | zero =>
      simp [continuous_const]
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      refine ⟨ih.1.add (hg n), ?_⟩
      rw [intervalIntegral.integral_add
        (ih.1.intervalIntegrable 0 period) ((hg n).intervalIntegrable 0 period),
        add_div, ih.2, hshift n, Nat.cast_succ, add_mul, one_mul]
  have hbound (x : ℝ) :
      (∑ j ∈ Finset.range q, g j x) ≤ (q : ℝ) * B^2 := by
    simpa [g] using ha (z x) (hz x)
  apply le_of_mul_le_mul_left _ hqr
  rw [← (hsum q).2]
  calc
    _ ≤ (∫ _x in (0 : ℝ)..period, (q : ℝ) * B^2) / period := by
      apply div_le_div_of_nonneg_right _ hper.le
      refine intervalIntegral.integral_mono_on hper.le
        ((hsum q).1.intervalIntegrable 0 period)
        (continuous_const.intervalIntegrable 0 period) ?_
      intro x _
      exact hbound x
    _ = (q : ℝ) * B^2 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        div_eq_iff hper.ne', mul_comm]

end Sample

end TwistBand
