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

namespace Chain

abbrev Vec := ℕ → ℂ

def inc (w : Vec) (j : ℕ) := w (j+1) - w j

def integrate (D : Vec) (j : ℕ) := ∑ i ∈ Finset.range j, D i

def total (q : ℕ) (D : Vec) := integrate D q

def mass (q : ℕ) (F : Vec) (r : ℝ) : Prop :=
  ∑ j ∈ Finset.range q, ‖F j‖ ≤ q*r

def size (q : ℕ) (D : Vec) (r : ℝ) : Prop :=
  ∑ j ∈ Finset.range q, ‖D j‖^2 ≤ q*r^2

def positive (q : ℕ) (M : ℝ) (a : Vec) : Prop :=
  ∀ j < q, M⁻¹ ≤ ((a j)⁻¹).re ∧ ‖(a j)⁻¹‖ ≤ M

def primitive (B F : Vec) (j : ℕ) := -integrate F (j+1) - B j

def balance (q : ℕ) (a G : Vec) :=
  -(total q (fun j => G j / a j)) / (total q (fun j => (a j)⁻¹))

def solve (q : ℕ) (a B F : Vec) (j : ℕ) :=
  if j < q then (primitive B F j + balance q a (primitive B F)) / a j else 0

def multiplier (M : ℝ) := M*(1+M^2)

def fixed (q : ℕ) (D : Vec) : Prop := total q D = 0 ∧ ∀ j, q ≤ j → D j = 0

def system (q : ℕ) (a B F D : Vec) : Prop :=
  ∀ j, 0 < j → j < q →
    (a j*D j + B j) - (a (j-1)*D (j-1) + B (j-1)) + F j = 0

end Chain

end TwistBand
