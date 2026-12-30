-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DivisionCost
public import TwistBand.DivisionBackward
public import TwistBand.SolutionMean
public import TwistBand.SolutionSup
public import TwistBand.Extension
public import TwistBand.Converse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

open Divisors Division Spectral

def DivisionCoefficients : Prop :=
  ∀ {f : Fn} {α r v : ℝ}, sumControl α f r → |v| ≤ r → shiftLaw f r → ∀ n : ℤ,
    coefficient (row (solution α f) v) n = coefficient (row f v) n / symbol α n

def Reconstruction : Prop :=
  ∀ {r d : ℝ}, 0 < d → d < r → ∀ {f : Fn}, StripFunction r f →
    ∀ z ∈ strip (r-d), (∑' n : ℤ, coefficient (row f 0) n * wave n z) = f z

theorem divide_on_strip (coef : DivisionCoefficients) (recov : Reconstruction)
    {α C r η : ℝ} {B Q : ℕ} (ha : Irrational (α/period))
    (hc : 0 < C) (h : weightedBound α C B Q) (hq : 0 < Q)
    (hη : 0 < η) (he : η ≤ 1) (hr : η / Q < r) :
    rightInverse α r (η/Q) (2 * inverseCost C B Q η) := by
  intro f hf hm
  have hd : 0 < η / Q := by positivity
  have hrp := hd.trans hr
  have hr' := sub_pos.mpr hr
  obtain ⟨hsol,hs⟩ := solution_strip h hq hη he hr hf (analytic_uniform_bound hrp hf)
  have hrest := strip_restrict (sub_le_self r hd.le) hf
  have hshift := coefficient_shift hr' hrest
  have hcoeff (v : ℝ) (hv : |v| ≤ r-η/Q) := coef hs hv hshift
  obtain ⟨h2,h1⟩ := inverse_coefficients hc h hq hη he hr hf
  refine ⟨solution α f,hsol,solution_mean hr' hrest (hcoeff 0 (by simpa using hr'.le)),
    inverse_shift ha hs hm (recov hd hr hf),?_,?_⟩
  · intro X hX hx
    exact solution_l2 hsol (h2 X hX hx) hcoeff (fun _ hv => row_parseval hsol hv)
  · intro X hX hx
    apply solution_sup _ (h1 X hX hx)
    unfold inverseCost
    positivity

/-- Both real-shift inversions at all small width losses for a single denominator. -/
def InversionScale (α s C : ℝ) (B : ℕ) : Prop :=
  ∀ r η : ℝ, 0 < η → η ≤ 1 → η*s < r →
    rightInverse α r (η*s) (C*(η⁻¹)^B/s)

theorem scales_for_division (coef : DivisionCoefficients) (recov : Reconstruction)
    {α : ℝ} (ha : Admissible α) :
    ∃ C : ℝ, ∃ B : ℕ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ s : ℝ,
      0 < s ∧ s < ε ∧ InversionScale α s C B := by
  obtain ⟨C,B,hC,hsc⟩ := weighted_scales ha
  refine ⟨2*(1+C),B,by linarith,?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  obtain ⟨Q,hQ,hq⟩ := hsc N
  have hQ0 := (Nat.zero_le N).trans_lt hQ
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ0
  have hb : 1 / ε < (Q : ℝ) := hN.trans (by exact_mod_cast hQ)
  refine ⟨1/Q,by positivity,?_,?_⟩
  · rw [div_lt_iff₀ hQr, mul_comm]
    exact (div_lt_iff₀ he).mp hb
  intro r η heta het hr
  rw [← mul_div_assoc, mul_one] at hr ⊢
  rw [show 2*(1+C)*(η⁻¹)^B/(1/(Q:ℝ)) = 2*inverseCost C B Q η by
    unfold inverseCost; field_simp]
  exact divide_on_strip coef recov (admissible_irrational ha) hC hq hQ0 heta het hr

end TwistBand
