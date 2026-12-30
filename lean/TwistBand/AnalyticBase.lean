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
theorem base_lift_bilipschitz (V : ℝ → ℝ)
    (hV : AnalyticOnNhd ℝ V Set.univ) (hpos : ∀ y, 0 < deriv V y)
    (hlift : ∀ y, V (y + 2 * Real.pi) = V y + 2 * Real.pi) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ x y : ℝ, x ≤ y → m * (y-x) ≤ V y - V x ∧ V y - V x ≤ M * (y-x) := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by
    dsimp [p]
    positivity
  change ∀ y, V (y + p) = V y + p at hlift
  have hC : ContDiff ℝ 1 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    apply (hV x (Set.mem_univ x)).contDiffAt
  have hdiff : Differentiable ℝ V := hC.differentiable one_ne_zero
  have hcont : Continuous (deriv V) := hC.continuous_deriv le_rfl
  have hper : Function.Periodic (deriv V) p := by
    intro x
    have h : HasDerivAt (fun t => V (t + p)) (deriv V (x + p)) x := by
      simpa only [Function.comp_def, mul_one] using
        (hdiff (x + p)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const p)
    rw [show (fun t => V (t + p)) = (fun t => V t + p) from funext hlift] at h
    exact h.unique ((hdiff x).hasDerivAt.add_const p)
  have hne : (Set.Icc (0 : ℝ) p).Nonempty :=
    ⟨0, le_rfl, hp.le⟩
  obtain ⟨a, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨b, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hbounds : ∀ t : ℝ, deriv V a ≤ deriv V t ∧ deriv V t ≤ deriv V b := by
    intro t
    let k : ℤ := ⌊t / p⌋
    have hle : (k : ℝ) * p ≤ t :=
      (le_div_iff₀ hp).mp (Int.floor_le (t / p))
    have hlt : t < ((k : ℝ) + 1) * p :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / p))
    have hu : t - k • p ∈ Set.Icc (0 : ℝ) p := by
      rw [zsmul_eq_mul]
      exact ⟨sub_nonneg.mpr hle, by linarith⟩
    have heq : deriv V t = deriv V (t - k • p) := by
      simpa only [sub_add_cancel] using (hper.zsmul k) (t - k • p)
    rw [heq]
    exact ⟨hmin hu, hmax hu⟩
  refine ⟨deriv V a, deriv V b, hpos a, hpos b, ?_⟩
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · subst y
    simp
  · obtain ⟨c, _, hc⟩ :=
      exists_deriv_eq_slope V h hdiff.continuous.continuousOn hdiff.differentiableOn
    have hs : deriv V c = (V y - V x) / (y - x) := by
      simpa only [slope_def_field] using hc
    have hb := hbounds c
    rw [hs] at hb
    exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp hb.1,
      (div_le_iff₀ (sub_pos.mpr h)).mp hb.2⟩

end TwistBand
