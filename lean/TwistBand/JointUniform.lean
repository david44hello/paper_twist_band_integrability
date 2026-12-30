-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.TrialLimit
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma uniform_of_periodic {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Function.Periodic f period) : UniformContinuous f := by
  have ht : 0 < period := by
    unfold period
    positivity
  have huc : UniformContinuousOn f (Icc (-1 : ℝ) (period + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro x y hxy
  obtain ⟨h₀, h₁⟩ := lt_min_iff.mp hxy
  rw [Real.dist_eq] at h₁
  obtain ⟨h₂, h₃⟩ := abs_lt.mp h₁
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ ht).mp (Int.floor_le (x / period))
  have hn' : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x / period))
  have hx : x - (n : ℝ) * period ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith
  have hy : y - (n : ℝ) * period ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith
  have hper : Function.Periodic f ((n : ℝ) * period) := by
    simpa only [zsmul_eq_mul] using hf.zsmul n
  have heq (t : ℝ) : f (t - (n : ℝ) * period) = f t := by
    have he := hper (t - (n : ℝ) * period)
    rw [sub_add_cancel] at he
    exact he.symm
  have hdist : dist (x - (n : ℝ) * period) (y - (n : ℝ) * period) < d := by
    rw [Real.dist_eq, show x - (n : ℝ) * period - (y - (n : ℝ) * period) =
      x - y by ring, ← Real.dist_eq]
    exact h₀
  rw [← heq x, ← heq y]
  apply h <;> assumption

private lemma periodic_deriv_of_lift {u : ℝ → ℝ} (hl : Lift u)
    (hu : PositiveSpeed u) : Function.Periodic (deriv u) period := by
  have hd : Differentiable ℝ u := hu.1.differentiable (by simp)
  intro x
  have hs : HasDerivAt (fun z : ℝ => u (z + period))
      (deriv u (x + period)) x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hd (x + period)).hasDerivAt.comp x ((hasDerivAt_id x).add_const period)
  have he : (fun z : ℝ => u (z + period)) = (fun z => u z + period) :=
    funext hl
  rw [he] at hs
  exact hs.unique ((hd x).hasDerivAt.add_const period)

theorem uniform_shift {u : ℝ → ℝ} (hl : Lift u) (hu : PositiveSpeed u)
    {ρ : ℝ} (hp : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ/2 ∧ δ ≤ 1 ∧
      ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2 := by
  have hdisp : Function.Periodic (fun x : ℝ => u x - x) period := by
    intro x
    change u (x + period) - (x + period) = u x - x
    rw [hl x]
    ring
  have hdc : Continuous (fun x : ℝ => u x - x) :=
    hu.1.continuous.sub continuous_id
  have hdu : UniformContinuous (fun x : ℝ => u x - x) :=
    uniform_of_periodic hdc hdisp
  have huc : UniformContinuous u := by
    have h : UniformContinuous (fun x : ℝ => (u x - x) + x) :=
      hdu.add uniformContinuous_id
    simpa only [sub_add_cancel] using h
  have hder : UniformContinuous (deriv u) :=
    uniform_of_periodic (hu.1.continuous_deriv le_rfl)
      (periodic_deriv_of_lift hl hu)
  obtain ⟨a, ha, h₁⟩ :=
    Metric.uniformContinuous_iff.mp huc (ρ / 2) (half_pos hp)
  obtain ⟨b, hb, h₂⟩ :=
    Metric.uniformContinuous_iff.mp hder (ρ / 2) (half_pos hp)
  refine ⟨min (ρ / 2) (min 1 (min a b / 2)),
    lt_min (half_pos hp) (lt_min zero_lt_one (half_pos (lt_min ha hb))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro x y hxy
  have hab : dist x y < min a b := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_min_iff.mp (le_min_iff.mp hxy).2).2
      (half_lt_self (lt_min ha hb))
  obtain ⟨hxa, hxb⟩ := lt_min_iff.mp hab
  simpa only [Real.dist_eq] using And.intro (h₁ hxa).le (h₂ hxb).le

end Joint

end TwistBand
