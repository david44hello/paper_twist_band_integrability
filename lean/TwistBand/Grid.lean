-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Algebra.Order.Archimedean.Real.Hom

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem grid_inverse_square_step {δ t : ℝ} (hd : 0 < δ) (ht : δ ≤ t) :
    (t ^ 2)⁻¹ + 2 / (δ * (t + δ)) ≤ 2 / (δ * t) := by
  have ht0 : 0 < t := lt_of_lt_of_le hd ht
  have hsum : 0 < t + δ := add_pos ht0 hd
  have hterm : (t ^ 2)⁻¹ ≤ 2 / (t * (t + δ)) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht ht0.le]
  calc
    (t ^ 2)⁻¹ + 2 / (δ * (t + δ))
        ≤ 2 / (t * (t + δ)) + 2 / (δ * (t + δ)) :=
      add_le_add hterm le_rfl
    _ = 2 / (δ * t) := by
      field_simp <;> ring

private theorem grid_inverse_square_positive {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (hd : 0 < δ) (J : Finset ι) :
    ∀ r : ℝ, δ ≤ r → (∀ i ∈ J, r ≤ x i) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ ≤ |x i - x j|) →
      ∑ i ∈ J, (x i ^ 2)⁻¹ ≤ 2 / (δ * r) := by
  classical
  induction J using Finset.strongInductionOn with
  | _ s ih =>
    intro r hr hx hsep
    have hr0 : 0 < r := lt_of_lt_of_le hd hr
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s x hs
      have har : r ≤ x a := hx a ha
      have hda : δ ≤ x a := hr.trans har
      have htail : ∀ i ∈ s.erase a, x a + δ ≤ x i := by
        intro i hi
        obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
        have hg := hsep i him a ha hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin i him))] at hg
        linarith
      have hsep' : ∀ i ∈ s.erase a, ∀ j ∈ s.erase a,
          i ≠ j → δ ≤ |x i - x j| := by
        intro i hi j hj hij
        exact hsep i (Finset.mem_of_mem_erase hi) j
          (Finset.mem_of_mem_erase hj) hij
      have hind := ih (s.erase a) (Finset.erase_ssubset ha)
        (x a + δ) (by linarith) htail hsep'
      calc
        ∑ i ∈ s, (x i ^ 2)⁻¹ =
            (x a ^ 2)⁻¹ + ∑ i ∈ s.erase a, (x i ^ 2)⁻¹ :=
          (Finset.add_sum_erase s (fun i => (x i ^ 2)⁻¹) ha).symm
        _ ≤ (x a ^ 2)⁻¹ + 2 / (δ * (x a + δ)) :=
          add_le_add le_rfl hind
        _ ≤ 2 / (δ * x a) := grid_inverse_square_step hd hda
        _ ≤ 2 / (δ * r) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hd hr0)
            (mul_le_mul_of_nonneg_left har hd.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      positivity

theorem grid_inverse_square_bound {ι : Type*} (J : Finset ι) (x : ι → ℝ) (δ : ℝ)
    (hd : 0 < δ) (hx : ∀ i ∈ J, δ ≤ |x i|)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ ≤ |x i - x j|) :
    ∑ i ∈ J, (x i ^ 2)⁻¹ ≤ 4 / δ ^ 2 := by
  classical
  have hp : ∑ i ∈ J.filter (fun i => 0 ≤ x i), (x i ^ 2)⁻¹
      ≤ 2 / (δ * δ) := by
    apply grid_inverse_square_positive x δ hd _ δ le_rfl
    · intro i hi
      obtain ⟨hiJ, hi0⟩ := Finset.mem_filter.mp hi
      simpa only [abs_of_nonneg hi0] using hx i hiJ
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 hij
  have hn : ∑ i ∈ J.filter (fun i => ¬ 0 ≤ x i), ((-x i) ^ 2)⁻¹
      ≤ 2 / (δ * δ) := by
    apply grid_inverse_square_positive (fun i => -x i) δ hd _ δ le_rfl
    · intro i hi
      obtain ⟨hiJ, hi0⟩ := Finset.mem_filter.mp hi
      have hneg : x i < 0 := lt_of_not_ge hi0
      simpa only [abs_of_neg hneg] using hx i hiJ
    · intro i hi j hj hij
      change δ ≤ |-x i - -x j|
      rw [show -x i - -x j = x j - x i by ring]
      exact hsep j (Finset.mem_filter.mp hj).1 i
        (Finset.mem_filter.mp hi).1 hij.symm
  simp only [neg_sq] at hn
  calc
    ∑ i ∈ J, (x i ^ 2)⁻¹ =
        (∑ i ∈ J.filter (fun i => 0 ≤ x i), (x i ^ 2)⁻¹) +
        ∑ i ∈ J.filter (fun i => ¬ 0 ≤ x i), (x i ^ 2)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not J (fun i => 0 ≤ x i)
        (fun i => (x i ^ 2)⁻¹)).symm
    _ ≤ 2 / (δ * δ) + 2 / (δ * δ) := add_le_add hp hn
    _ = 4 / δ ^ 2 := by
      rw [pow_two, ← add_div]
      norm_num

end TwistBand
