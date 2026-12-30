-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Filters

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Row

private lemma cutoff_mode_deriv (c w z : ℂ) :
    HasDerivAt (fun t : ℂ => c * Complex.exp (w * t))
      (c * w * Complex.exp (w * z)) z := by
  have hi : HasDerivAt (fun t : ℂ => t) 1 z := hasDerivAt_id z
  simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using
    (hi.const_mul w).cexp.const_mul c

private lemma cutoff_sum_deriv (S : Finset ℤ) (a : ℤ → ℂ) (z : ℂ) :
    HasDerivAt
      (fun t : ℂ => ∑ n ∈ S, a n * Complex.exp (Complex.I * n * t))
      (∑ n ∈ S, a n * (Complex.I * n) * Complex.exp (Complex.I * n * z)) z := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (hasDerivAt_const z (0 : ℂ))
  | @insert n S hn ih =>
    simp only [Finset.sum_insert hn]
    exact (cutoff_mode_deriv (a n) (Complex.I * n) z).add ih

private lemma cutoff_mode_period (n : ℤ) (z : ℂ) :
    Complex.exp (Complex.I * n * (z + period)) =
      Complex.exp (Complex.I * n * z) := by
  have hp : Complex.exp (Complex.I * n * (period : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I n]
    congr 1
    unfold period
    push_cast
    ring
  rw [mul_add, Complex.exp_add, hp, mul_one]

private lemma cutoff_restrict_deriv {V : ℂ → ℂ} {d : ℂ} {y : ℝ}
    (h : HasDerivAt V d (y : ℂ)) :
    HasDerivAt (fun t : ℝ => V t) d y := by
  have hι : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := by
    rw [← Complex.ofReal_one]
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa only [Function.comp_def, one_smul] using h.scomp y hι

private lemma cutoff_trace_deriv {V : ℂ → ℂ}
    (hd : Differentiable ℂ V) (y : ℝ) :
    HasDerivAt (trace V) (deriv V (y : ℂ)).re y := by
  have hv := cutoff_restrict_deriv (y := y) (hd (y : ℂ)).hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hv

private lemma cutoff_deriv_real {V : ℂ → ℂ}
    (hd : Differentiable ℂ V)
    (hr : ∀ y : ℝ, V y = Complex.ofReal (trace V y)) (y : ℝ) :
    deriv V y = Complex.ofReal (deriv (trace V) y) := by
  have hv := cutoff_restrict_deriv (y := y) (hd (y : ℂ)).hasDerivAt
  have ht : HasDerivAt (fun t : ℝ => Complex.ofReal (trace V t))
      (Complex.ofReal (deriv (trace V) y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
      (cutoff_trace_deriv hd y).differentiableAt.hasDerivAt
  have he : (fun t : ℝ => V t) = (fun t : ℝ => Complex.ofReal (trace V t)) :=
    funext hr
  rw [he] at hv
  exact hv.unique ht

private lemma cutoff_deriv_trig {s : ℝ} {V : ℂ → ℂ}
    (S : Finset ℤ) (a : ℤ → ℂ)
    (hs : ∀ n ∈ S, |(n : ℝ)| * s ≤ 1)
    (hd : ∀ z : ℂ, deriv V z =
      1 + ∑ n ∈ S, a n * (Complex.I * n) * Complex.exp (Complex.I * n * z)) :
    trig s 1 (deriv V) := by
  refine ⟨insert 0 S, fun n =>
    (if n = 0 then (1 : ℂ) else 0) + a n * (Complex.I * n), ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_insert.mp hn with hzero | hmem
    · subst n
      simp
    · exact hs n hmem
  · intro z
    have hzero :
        (∑ n ∈ insert (0 : ℤ) S,
          (if n = 0 then (1 : ℂ) else 0) * Complex.exp (Complex.I * n * z)) = 1 := by
      simp [ite_mul]
    rw [hd z]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hzero]
    by_cases h0 : (0 : ℤ) ∈ S
    · rw [Finset.insert_eq_of_mem h0]
    · rw [Finset.sum_insert h0]
      simp

theorem cutoff_lift_laws {s : ℝ} {V : ℂ → ℂ} (h : CutoffLift s V) :
    AnalyticOnNhd ℂ V univ ∧
    (∀ z : ℂ, V (z + period) = V z + period) ∧
    Lift (trace V) ∧ ContDiff ℝ 1 (trace V) ∧
    (∀ y : ℝ, V y = Complex.ofReal (trace V y)) ∧
    (∀ y : ℝ, deriv V y = Complex.ofReal (deriv (trace V) y)) ∧
    trig s 1 (deriv V) := by
  obtain ⟨hsym, S, a, hs, hV⟩ := h
  have hd (z : ℂ) : HasDerivAt V
      (1 + ∑ n ∈ S, a n * (Complex.I * n) * Complex.exp (Complex.I * n * z)) z := by
    rw [funext hV]
    exact (hasDerivAt_id z).add (cutoff_sum_deriv S a z)
  have hdiff : Differentiable ℂ V := fun z => (hd z).differentiableAt
  have ha : AnalyticOnNhd ℂ V univ := by
    intro z _
    apply hdiff.analyticAt
  have hp : ∀ z : ℂ, V (z + period) = V z + period := by
    intro z
    rw [hV (z + period), hV z]
    simp only [cutoff_mode_period]
    ring
  have hl : Lift (trace V) := by
    intro y
    simp only [trace, Complex.ofReal_add, hp, Complex.add_re, Complex.ofReal_re]
  have hr : ∀ y : ℝ, V y = Complex.ofReal (trace V y) := by
    intro y
    have hc := hsym (y : ℂ)
    rw [Complex.conj_ofReal] at hc
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hc
      rw [Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  have hcont : Continuous (deriv V) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact (ha z (mem_univ z)).deriv.continuousAt
  have hcd : ContDiff ℝ 1 (trace V) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (cutoff_trace_deriv hdiff y).differentiableAt, ?_⟩
    have he : deriv (trace V) = fun y : ℝ => (deriv V (y : ℂ)).re :=
      funext fun y => (cutoff_trace_deriv hdiff y).deriv
    rw [he]
    exact Complex.continuous_re.comp (hcont.comp Complex.continuous_ofReal)
  exact ⟨ha, hp, hl, hcd, hr, cutoff_deriv_real hdiff hr,
    cutoff_deriv_trig S a hs (fun z => (hd z).deriv)⟩

end TwistBand
