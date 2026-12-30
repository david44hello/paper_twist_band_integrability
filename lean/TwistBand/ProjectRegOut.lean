-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Projection

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}

private lemma analyticAt_finite_sum (s : Finset ℤ)
    (f : ℤ → ComplexPlane → ℂ) (z : ComplexPlane)
    (hf : ∀ n ∈ s, AnalyticAt ℂ (f n) z) :
    AnalyticAt ℂ (fun p => ∑ n ∈ s, f n p) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : AnalyticAt ℂ (f a) z :=
      hf a (Finset.mem_insert_self a s)
    have hs : AnalyticAt ℂ (fun p => ∑ n ∈ s, f n p) z :=
      ih (fun n hn => hf n (Finset.mem_insert.mpr (Or.inr hn)))
    exact ha'.add hs

theorem polynomial_regular (h : DivisionData A H I α d η K Q) (w : ℝ) :
    AnalyticOnNhd ℂ (Function.uncurry (out w (K*Q) H)) (closedBox α r d) ∧
    ∀ t : ℂ, Function.Periodic (sectionAt (out w (K*Q) H) t) (period:ℂ) := by
  constructor
  · intro z hz
    have ht : z.2 ∈ Metric.closedBall (α : ℂ) d := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz.2
    have hfst : AnalyticAt ℂ (fun p : ComplexPlane => p.1) z := by
      apply (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    have hsnd : AnalyticAt ℂ (fun p : ComplexPlane => p.2) z := by
      apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    change AnalyticAt ℂ (fun p : ComplexPlane =>
      ∑ n ∈ support (K*Q), factor w (K*Q) n * H n p.2 * wave n p.1) z
    refine analyticAt_finite_sum (support (K*Q))
      (fun n p => factor w (K*Q) n * H n p.2 * wave n p.1) z ?_
    intro n hn
    have hH : AnalyticAt ℂ (H n) z.2 := (h.modes n hn).an z.2 ht
    have hw : AnalyticAt ℂ (wave n) z.1 := by
      refine DifferentiableOn.analyticAt (s := Set.univ) ?_ Filter.univ_mem
      unfold wave
      fun_prop
    have hc : AnalyticAt ℂ (fun _ : ComplexPlane => factor w (K*Q) n) z :=
      analyticAt_const
    exact (hc.mul (hH.comp hsnd)).mul (hw.comp hfst)
  · intro t z
    unfold sectionAt out polynomial
    refine Finset.sum_congr rfl ?_
    intro n _
    have hp : Complex.exp (Complex.I * ((n : ℝ) : ℂ) * (period : ℂ)) = 1 := by
      unfold period
      push_cast
      convert Complex.exp_int_mul_two_pi_mul_I n using 1
      congr 1
      ring
    unfold wave
    rw [mul_add, Complex.exp_add, hp, mul_one]

end Projected

end TwistBand
