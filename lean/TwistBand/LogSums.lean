-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Cocycle
public import TwistBand.IrrationalShift
public import TwistBand.SpeedBound
public import TwistBand.Tangents

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Tangents

private lemma log_sums_deriv_bounds {g : ℝ → ℝ} {m M d z : ℝ}
    (hg : HasDerivAt g d z)
    (hs : ∀ x y : ℝ, x ≤ y →
      m * (y - x) ≤ g y - g x ∧ g y - g x ≤ M * (y - x)) :
    m ≤ d ∧ d ≤ M := by
  have hlo : Monotone (fun t : ℝ => g t - m * t) := by
    intro a b hab
    change g a - m * a ≤ g b - m * b
    have h := (hs a b hab).1
    rw [mul_sub] at h
    linarith
  have hhi : Monotone (fun t : ℝ => M * t - g t) := by
    intro a b hab
    change M * a - g a ≤ M * b - g b
    have h := (hs a b hab).2
    rw [mul_sub] at h
    linarith
  have hlin (c : ℝ) : HasDerivAt (fun t : ℝ => c * t) c z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
  have hl : 0 ≤ d - m := by
    rw [← (hg.sub (hlin m)).deriv]
    apply hlo.deriv_nonneg
  have hu : 0 ≤ M - d := by
    rw [← ((hlin M).sub hg).deriv]
    apply hhi.deriv_nonneg
  exact ⟨sub_nonneg.mp hl, sub_nonneg.mp hu⟩

private lemma log_sums_iterate {f V : ℝ → ℝ} {α : ℝ}
    (hv : BaseConjugacy f α V) (hf : ContDiff ℝ 1 f)
    (hp : ∀ x, 0 < deriv f x) (n : ℕ) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (f^[n]) d (V x) ∧ 0 < d ∧
      f^[n] (V x) = V (x + n * α) ∧
      Real.log d = ∑ j ∈ Finset.range n, Real.log (deriv f (V (x+j*α))) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  induction n with
  | zero =>
      refine ⟨1, ?_, zero_lt_one, ?_, ?_⟩
      · exact hasDerivAt_id (V x)
      · simp
      · simp
  | succ n ih =>
      obtain ⟨d, hd, hdpos, hiter, hlog⟩ := ih
      rw [Function.iterate_succ']
      refine ⟨deriv f (f^[n] (V x)) * d, ?_,
        mul_pos (hp _) hdpos, ?_, ?_⟩
      · exact (hdf (f^[n] (V x))).hasDerivAt.comp (V x) hd
      · rw [Function.comp_apply, hiter, hv.2.2.2, Nat.cast_succ,
          add_mul, one_mul, add_assoc]
      · rw [Real.log_mul (hp _).ne' hdpos.ne', hlog, hiter,
          Finset.sum_range_succ]
        exact add_comm _ _

theorem bounded_log_sums {f V : ℝ → ℝ} {α m M : ℝ}
    (hv : BaseConjugacy f α V) (hf : ContDiff ℝ 1 f) (hp : ∀ x, 0 < deriv f x)
    (hm : 0 < m) (hM : 0 < M) (ho : orbitBounds f m M) :
    ∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |∑ j ∈ Finset.range n, Real.log (deriv f (V (x+j*α)))| ≤ C := by
  refine ⟨max (-Real.log m) (Real.log M), ?_⟩
  intro n x
  obtain ⟨d, hd, hdpos, _, hlog⟩ := log_sums_iterate hv hf hp n x
  have hb : m ≤ d ∧ d ≤ M := log_sums_deriv_bounds hd (ho n)
  rw [← hlog, abs_le]
  constructor
  · calc
      -max (-Real.log m) (Real.log M) ≤ -(-Real.log m) :=
        neg_le_neg (le_max_left _ _)
      _ = Real.log m := neg_neg _
      _ ≤ Real.log d := Real.log_le_log hm hb.1
  · exact (Real.log_le_log hdpos hb.2).trans (le_max_right _ _)

end TwistBand
