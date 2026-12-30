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

private theorem secant_accumulate (w : ℕ → ℝ) (d : ℝ) (N : ℕ)
    (hw : ∀ j < N, d ≤ w (j+1) - w j) :
    ∀ j : ℕ, j ≤ N → (j : ℝ) * d ≤ w j - w 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hj' : j < N := hj
    rw [Nat.cast_succ, add_mul, one_mul]
    calc
      _ ≤ (w j - w 0) + (w (j+1) - w j) :=
        add_le_add (ih hj'.le) (hw j hj')
      _ = w (j+1) - w 0 := by ring

private theorem secant_sum_upper (u v b : ℕ → ℝ) (h C c : ℝ) (N : ℕ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hc : 0 < c) (hn : 0 < N)
    (hu : ∀ j ≤ N, |u j| ≤ C * h)
    (hb : ∀ j < N, c ≤ b j)
    (hv : ∀ j < N, |v (j+1) - v j| ≤ C * h^2)
    (he : ∀ j < N, |u (j+1) - u j - b j * v j| ≤ C * h^2) :
    v 0 ≤ N * C * h^2 + (2*C*h + N*C*h^2) / (N*c) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hNc : 0 < (N : ℝ) * c := mul_pos hN hc
  by_contra! hbad
  have hlarge : 2*C*h + N*C*h^2 < (v 0 - N*C*h^2) * (N*c) := by
    apply (div_lt_iff₀ hNc).mp
    linarith only [hbad]
  have hbase : 0 ≤ v 0 - N*C*h^2 := by
    have hq : 0 ≤ (2*C*h + N*C*h^2) / (N*c) := by positivity
    linarith only [hbad, hq]
  have hvlow := secant_accumulate v (-(C * h^2)) N
    (fun j hj => (abs_le.mp (hv j hj)).1)
  have hinc : ∀ j < N,
      c * (v 0 - N*C*h^2) - C*h^2 ≤ u (j+1) - u j := by
    intro j hj
    have hjr : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    have hcmp : (j : ℝ) * C * h^2 ≤ N * C * h^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hjr hC) (sq_nonneg h)
    have hlow : v 0 - N*C*h^2 ≤ v j := by
      linarith only [hvlow j hj.le, hcmp]
    have hprod : c * (v 0 - N*C*h^2) ≤ b j * v j :=
      mul_le_mul (hb j hj) hlow hbase (hc.le.trans (hb j hj))
    linarith only [hprod, (abs_le.mp (he j hj)).1]
  have htotal := secant_accumulate u _ N hinc N le_rfl
  have hu0 := (abs_le.mp (hu 0 (Nat.zero_le N))).1
  have huN := (abs_le.mp (hu N le_rfl)).2
  linarith only [hlarge, htotal, hu0, huN]

theorem secant_sum (u v b : ℕ → ℝ) (h C c : ℝ) (N : ℕ)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hc : 0 < c) (hn : 0 < N)
    (hu : ∀ j ≤ N, |u j| ≤ C * h)
    (hb : ∀ j < N, c ≤ b j)
    (hv : ∀ j < N, |v (j+1) - v j| ≤ C * h^2)
    (he : ∀ j < N, |u (j+1) - u j - b j * v j| ≤ C * h^2) :
    |v 0| ≤ N * C * h^2 + (2*C*h + N*C*h^2) / (N*c) := by
  refine abs_le.mpr ⟨?_, secant_sum_upper u v b h C c N hh hC hc hn hu hb hv he⟩
  have hu' : ∀ j ≤ N, |(-u j)| ≤ C * h := by
    intro j hj
    rw [abs_neg]
    exact hu j hj
  have hv' : ∀ j < N, |(-v (j+1)) - (-v j)| ≤ C * h^2 := by
    intro j hj
    rw [show (-v (j+1)) - (-v j) = -(v (j+1) - v j) by ring, abs_neg]
    exact hv j hj
  have he' : ∀ j < N,
      |(-u (j+1)) - (-u j) - b j * (-v j)| ≤ C * h^2 := by
    intro j hj
    rw [show (-u (j+1)) - (-u j) - b j * (-v j) =
      -(u (j+1) - u j - b j * v j) by ring, abs_neg]
    exact he j hj
  have hneg := secant_sum_upper (fun j => -u j) (fun j => -v j) b h C c N
    hh hC hc hn hu' hb hv' he'
  linarith only [hneg]

end TwistBand
