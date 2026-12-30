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

private lemma reduce_period {f : ℝ → ℝ} {p : ℝ}
    (hpos : 0 < p) (hp : Function.Periodic f p) (x : ℝ) :
    ∃ n : ℤ, 0 ≤ x - (n : ℝ) * p ∧ x - (n : ℝ) * p < p ∧
      ∀ y : ℝ, f (y + (x - (n : ℝ) * p)) = f (y + x) := by
  let n : ℤ := ⌊x / p⌋
  have hlo : (n : ℝ) * p ≤ x :=
    (le_div_iff₀ hpos).mp (Int.floor_le (x / p))
  have hhi : x < ((n : ℝ) + 1) * p :=
    (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (x / p))
  rw [add_mul, one_mul] at hhi
  refine ⟨n, sub_nonneg.mpr hlo, by linarith only [hhi], ?_⟩
  intro y
  have hn : Function.Periodic f ((n : ℝ) * p) := by
    simpa only [zsmul_eq_mul] using hp.zsmul n
  simpa only [add_assoc, sub_add_cancel] using
    (hn (y + (x - (n : ℝ) * p))).symm

private lemma positive_period_bound {f : ℝ → ℝ} (hc : Continuous f)
    {y : ℝ} (hne : f y ≠ f 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, 0 < p → Function.Periodic f p → δ ≤ p := by
  have hd : 0 < dist (f y) (f 0) := dist_pos.mpr hne
  have hcont : ContinuousAt f 0 := hc.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont _ hd
  refine ⟨δ, hδ, ?_⟩
  intro p hpos hp
  obtain ⟨n, hlo, hhi, he⟩ := reduce_period hpos hp y
  by_contra! hlt
  have hr : dist (y - (n : ℝ) * p) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo]
    exact hhi.trans hlt
  have hf : f (y - (n : ℝ) * p) = f y := by
    simpa only [zero_add] using he 0
  have hbad : dist (f (y - (n : ℝ) * p)) (f 0) < dist (f y) (f 0) := by
    apply hclose
    exact hr
  rw [hf] at hbad
  exact (lt_irrefl _) hbad

private lemma least_positive_period {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ p : ℝ, 0 < p → Function.Periodic f p → δ ≤ p) :
    ∃ p : ℝ, 0 < p ∧ Function.Periodic f p ∧
      ∀ q : ℝ, 0 < q → Function.Periodic f q → p ≤ q := by
  let S : Set ℝ := {p | 0 < p ∧ Function.Periodic f p}
  have hpi : 0 < 2 * Real.pi := by positivity
  have hne : S.Nonempty := ⟨2 * Real.pi, hpi, hp⟩
  have hlower : ∀ p ∈ S, δ ≤ p := by
    intro p h
    exact hbound p h.1 h.2
  have hbdd : BddBelow S := ⟨δ, hlower⟩
  have hinf : 0 < sInf S := hδ.trans_le (le_csInf hne hlower)
  obtain ⟨p, hpS, hpt⟩ := exists_lt_of_csInf_lt hne
    (show sInf S < sInf S + sInf S by linarith only [hinf])
  change 0 < p ∧ Function.Periodic f p at hpS
  refine ⟨p, hpS.1, hpS.2, ?_⟩
  intro q hqpos hq
  by_contra! hqp
  have hsub : p - q ∈ S := by
    refine ⟨sub_pos.mpr hqp, ?_⟩
    intro x
    have hh := hq (x + (p - q))
    rw [add_assoc, sub_add_cancel, hpS.2 x] at hh
    exact hh.symm
  have hqS : q ∈ S := ⟨hqpos, hq⟩
  have h₁ := csInf_le hbdd hsub
  have h₂ := csInf_le hbdd hqS
  linarith only [hpt, h₁, h₂]

private lemma period_integer_multiple {f : ℝ → ℝ} {p : ℝ}
    (hpos : 0 < p) (hp : Function.Periodic f p)
    (hmin : ∀ q : ℝ, 0 < q → Function.Periodic f q → p ≤ q)
    (x : ℝ) (hx : Function.Periodic f x) :
    ∃ n : ℤ, x = (n : ℝ) * p := by
  obtain ⟨n, hlo, hhi, he⟩ := reduce_period hpos hp x
  refine ⟨n, ?_⟩
  apply sub_eq_zero.mp
  by_contra hne
  have hrpos : 0 < x - (n : ℝ) * p := lt_of_le_of_ne hlo (Ne.symm hne)
  have hr : Function.Periodic f (x - (n : ℝ) * p) := by
    intro z
    exact (he z).trans (hx z)
  exact (not_le_of_gt hhi) (hmin _ hrpos hr)

theorem constant_displacement (f : ℝ → ℝ) (α : ℝ)
    (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi))
    (ha : Function.Periodic f α) (hi : Irrational (α / (2 * Real.pi))) :
    ∀ y, f y = f 0 := by
  intro y
  by_contra hne
  obtain ⟨δ, hδ, hbound⟩ := positive_period_bound hc hne
  obtain ⟨p, hpos, hper, hmin⟩ := least_positive_period hp hδ hbound
  obtain ⟨m, hm⟩ := period_integer_multiple hpos hper hmin α ha
  obtain ⟨n, hn⟩ := period_integer_multiple hpos hper hmin (2 * Real.pi) hp
  refine hi ⟨(m : ℚ) / (n : ℚ), ?_⟩
  push_cast
  rw [hm, hn, mul_div_mul_right _ _ (ne_of_gt hpos)]

end TwistBand
