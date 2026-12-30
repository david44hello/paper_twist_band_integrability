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

theorem transfer_of_bounded_sums {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (minimal : ∀ x : X, Dense (Set.range fun n : ℤ => (T ^ n) x))
    (φ : X → ℝ) (hc : Continuous φ) (S : ℤ → X → ℝ) (hs : ∀ n, Continuous (S n))
    (hb : ∃ C : ℝ, ∀ n x, |S n x| ≤ C)
    (hrec : ∀ n x, S (n + 1) x = φ x + S n (T x)) :
    ∃ B : X → ℝ, Continuous B ∧ ∀ x, B (T x) = B x - φ x := by
  obtain ⟨C, hC⟩ := hb
  have hle (n : ℤ) (x : X) : S n x ≤ C :=
    (le_abs_self _).trans (hC n x)
  let B : X → ℝ := fun x => ⨆ n : ℤ, S n x
  have hbd (x : X) : BddAbove (Set.range fun n : ℤ => S n x) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hle n x
  have hSB (n : ℤ) (x : X) : S n x ≤ B x :=
    le_ciSup (hbd x) n
  have hB_le (x : X) {a : ℝ} (ha : ∀ n : ℤ, S n x ≤ a) : B x ≤ a := by
    change (⨆ n : ℤ, S n x) ≤ a
    exact ciSup_le ha
  have hB (x : X) : B (T x) = B x - φ x := by
    apply le_antisymm
    · apply hB_le
      intro n
      have h := hSB (n + 1) x
      rw [hrec] at h
      linarith only [h]
    · apply sub_le_iff_le_add.mpr
      apply hB_le
      intro n
      have h := hrec (n - 1) x
      rw [sub_add_cancel] at h
      linarith only [h, hSB (n - 1) (T x)]
  have hpos : Continuous (fun x => B x - B (T x)) := by
    simp only [hB, sub_sub_cancel]
    exact hc
  have hneg : Continuous (fun x => B x - B (T.symm x)) := by
    have heq : (fun x => B x - B (T.symm x)) =
        (fun x => -φ (T.symm x)) := by
      funext x
      have h := hB (T.symm x)
      rw [T.apply_symm_apply] at h
      linarith only [h]
    rw [heq]
    exact (hc.comp T.symm.continuous).neg
  have hcomp (U V : X ≃ₜ X)
      (hu : Continuous (fun x => B x - B (U x)))
      (hv : Continuous (fun x => B x - B (V x))) :
      Continuous (fun x => B x - B (U (V x))) := by
    have heq : (fun x => B x - B (U (V x))) =
        (fun x => (B x - B (V x)) + (B (V x) - B (U (V x)))) := by
      funext x
      ring
    rw [heq]
    exact hv.add (hu.comp V.continuous)
  have hmul (U V : X ≃ₜ X)
      (hu : Continuous (fun x => B x - B (U x)))
      (hv : Continuous (fun x => B x - B (V x))) :
      Continuous (fun x => B x - B ((U * V) x)) := by
    first
    | exact hcomp U V hu hv
    | exact hcomp V U hv hu
  have hpow (n : ℤ) : Continuous (fun x => B x - B ((T ^ n) x)) := by
    induction n using Int.induction_on with
    | zero =>
      rw [zpow_zero]
      change Continuous (fun x : X => B x - B x)
      simp only [sub_self]
      exact continuous_const
    | succ k ih =>
      rw [zpow_add, zpow_one]
      exact hmul _ _ ih hpos
    | pred k ih =>
      rw [zpow_sub, zpow_one]
      exact hmul _ _ ih hneg
  let M : ℝ := ⨆ x : X, B x
  have hbdB : BddAbove (Set.range B) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hB_le x (fun n => hle n x)
  have hBM (x : X) : B x ≤ M :=
    le_ciSup hbdB x
  refine ⟨B, ?_, hB⟩
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto B (𝓝 x) (𝓝 (B x))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hex : ∃ (z : X) (k : ℤ), M - ε / 3 < S k z := by
    by_contra! h
    have hm : M ≤ M - ε / 3 := by
      change (⨆ z : X, B z) ≤ M - ε / 3
      apply ciSup_le
      intro z
      exact hB_le z (fun k => h z k)
    linarith only [hm, hε]
  obtain ⟨z, k, hz⟩ := hex
  let U : Set X := {y | M - ε / 3 < S k y}
  have hU : IsOpen U := isOpen_lt continuous_const (hs k)
  have hzU : z ∈ U := hz
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp (minimal x z) U hU hzU
  obtain ⟨n, rfl⟩ := hw'
  have hnear : ∀ᶠ y in 𝓝 x, (T ^ n) y ∈ U := by
    exact (hU.preimage (T ^ n).continuous).mem_nhds
      (show x ∈ (T ^ n) ⁻¹' U from hw)
  let D : X → ℝ := fun y => B y - B ((T ^ n) y)
  have hD : Tendsto D (𝓝 x) (𝓝 (D x)) :=
    (hpow n).continuousAt
  have hosc : ∀ᶠ y in 𝓝 x, dist (D y) (D x) < ε / 3 :=
    Metric.tendsto_nhds.mp hD (ε / 3) (by positivity)
  filter_upwards [hnear, hosc] with y hy hd
  change M - ε / 3 < S k ((T ^ n) x) at hw
  change M - ε / 3 < S k ((T ^ n) y) at hy
  have hxl : M - ε / 3 < B ((T ^ n) x) :=
    hw.trans_le (hSB k _)
  have hyl : M - ε / 3 < B ((T ^ n) y) :=
    hy.trans_le (hSB k _)
  rw [Real.dist_eq, abs_lt] at hd ⊢
  dsimp only [D] at hd
  constructor <;>
    linarith only [hd.1, hd.2, hxl, hyl, hBM ((T ^ n) x), hBM ((T ^ n) y), hε]

end TwistBand
