-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Weights
public import TwistBand.DivisionMajorant
public import TwistBand.DivisionShift
public import TwistBand.DivisionAnalytic
public import TwistBand.DivisionSymmetry
public import TwistBand.RowParseval
public import TwistBand.DivisionLTwo
public import TwistBand.DivisionLOne
public import TwistBand.HolomorphicCoefficients
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Spectral Divisors Division

def inverseCost (C : ℝ) (B Q : ℕ) (η : ℝ) := (1+C)*(Q : ℝ)*(η⁻¹)^B

theorem weighted_cost {α C η : ℝ} {B Q : ℕ} (hc : 0 < C)
    (h : weightedBound α C B Q) (hη : 0 < η) (he : η ≤ 1) :
    (∑' n : ℤ, weight α Q η n) ≤ (inverseCost C B Q η)^2 := by
  apply (h η hη he).2.trans
  have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr he
  have hC : C ≤ (1+C)^2 := by nlinarith [sq_nonneg C]
  have hp : 1 ≤ (η⁻¹)^B := one_le_pow₀ h1
  unfold inverseCost
  rw [mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    (by nlinarith only [hp]) (by positivity) (by positivity)

theorem solution_strip {α C η r : ℝ} {B Q : ℕ} {f : Fn}
    (h : weightedBound α C B Q) (hQ : 0 < Q)
    (hη : 0 < η) (he : η ≤ 1) (hr : η/Q < r) (hf : StripFunction r f)
    (hc : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ strip r, ‖f z‖ ≤ M) :
    StripFunction (r-η/Q) (solution α f) ∧ sumControl α f (r-η/Q) := by
  obtain ⟨M,hM,hb⟩ := hc
  have hrp : 0 < r := lt_trans (by positivity) hr
  have ht := coefficient_shift hrp hf
  have hx := coefficient_decay hrp hf ht hb 0 (by simpa using hrp.le)
  have hh : ∀ n, ‖coefficient (row f 0) n‖ ≤ M * Real.exp (-r * |(n : ℝ)|) := by
    simpa only [abs_zero, sub_zero] using hx
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hs := normal_majorant hQ hη hr ⟨M,hM,hh⟩ (h (η/4) (by positivity) (by linarith)).1
  have hd : r-η/Q < r-η/(2*Q) := by
    apply sub_lt_sub_left
    exact div_lt_div_of_pos_left hη hq (by linarith)
  obtain ⟨ha,hp⟩ := solution_analytic hd hs
  refine ⟨⟨ha,hp,fun z _ => solution_symmetry hrp.le hf z⟩,?_⟩
  obtain ⟨g,hg,hg'⟩ := hs
  exact ⟨g,hg,fun n z hz => hg' n z (le_trans hz hd.le)⟩

theorem inverse_coefficients {α C η r : ℝ} {B Q : ℕ} {f : Fn}
    (hc : 0 < C) (h : weightedBound α C B Q) (hQ : 0 < Q)
    (hη : 0 < η) (he : η ≤ 1) (hr : η/Q < r) (hf : StripFunction r f) :
    let K := 2 * inverseCost C B Q η
    (∀ X : ℝ, 0 ≤ X → rowBound 1 f r X → l2control α f (r-η/Q) (K*X)) ∧
    ∀ X : ℝ, 0 ≤ X → rowBound 2 f r X → l1control α f (r-η/Q) (K*X) := by
  have hχ := coefficient_shift (lt_trans (by positivity) hr) hf
  have hM : 0 ≤ inverseCost C B Q η := by unfold inverseCost; positivity
  have hw := weighted_cost hc h hη he
  have hs := (h η hη he).1
  constructor
  · intro X hX hb
    refine solution_squared hQ hη hr hX ?_ hχ hs (hw.trans ?_)
    · intro v hv n
      exact (coefficient_one hf hv n).trans (by simpa only [pow_one] using hb v hv)
    · nlinarith [sq_nonneg (inverseCost C B Q η)]
  · intro X hX hb
    refine solution_absolute hQ hη hr hX hM ?_ hχ hs hw
    intro v hv s
    have hsum := row_parseval hf hv
    have hz := hsum.summable.sum_le_tsum s (fun n _ => sq_nonneg _)
    rw [hsum.tsum_eq] at hz
    exact hz.trans (hb v hv)

end TwistBand
