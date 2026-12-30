-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ShiftLaw
public import TwistBand.HolomorphicCoefficients
public import TwistBand.RealPartial
public import TwistBand.TailSeries
public import TwistBand.TailRate
public import TwistBand.Extension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Spectral
open Cutoff
open scoped ComplexConjugate

def SeriesInversion : Prop := ∀ f : ℝ → ℂ, Continuous f → Function.Periodic f period →
  Summable (fun n : ℤ => ‖coefficient f n‖) → ∀ x : ℝ,
  (∑' n : ℤ, coefficient f n * wave n x) = f x

/-- Compare one output row with the two boundary rows before summing the tails. -/
theorem partial_bound (inv : SeriesInversion) {f : ℂ → ℂ} {s r M : ℝ}
    (hs : 0 < s) (hr : s < r) (hm : 0 ≤ M) (hf : StripFunction r f)
    (hb : ∀ z ∈ strip r, ‖f z‖ ≤ M) :
    ∀ z ∈ strip s, ‖f z - partialPoly f s z‖ ≤
      2*M*Real.exp (-(r-s)*(16/s)) / (1-Real.exp (-(r-s))) := by
  intro z hz
  have hp := hs.trans hr
  have hshift := coefficient_shift hp hf
  have hv : |z.im| ≤ r := le_trans hz hr.le
  let u := row f z.im
  have hcont : Continuous u := by
    apply hf.1.continuousOn.comp_continuous (show Continuous
      (fun x : ℝ => (x : ℂ) + z.im * Complex.I) from by fun_prop)
    intro x
    simpa [strip] using hv
  have hper : Function.Periodic u period := by
    intro x
    unfold u row
    rw [Complex.ofReal_add,add_right_comm]
    exact hf.2.1 _
  let c := fun n : ℤ => coefficient u n * wave n z.re
  have hnorm (n : ℤ) : ‖c n‖ = ‖coefficient u n‖ := by
    simp [c, wave, norm_mul, Complex.norm_exp]
  have hc (n : ℤ) : ‖c n‖ ≤ M * Real.exp (-(r-s) * |(n:ℝ)|) := by
    rw [hnorm]
    apply (coefficient_decay hp hf hshift hb z.im hv n).trans
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_sub_left hz r)) (abs_nonneg _)
  obtain ⟨hsm,hle⟩ := geometric_tail hs hr hm c hc
  have hsum : Summable (fun n => ‖coefficient u n‖) := hsm.norm.congr hnorm
  have he : (∑' n, c n) = f z := by
    refine (inv u hcont hper hsum z.re).trans ?_
    simp only [u,row,Complex.re_add_im]
  have he' (n : ℤ) : c n = coefficient (row f 0) n * wave n z := by
    unfold c u
    rw [hshift z.im hv n]
    unfold wave
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp <;> ring
  rw [he] at hle
  simpa only [he',partialPoly] using hle

end Spectral

end TwistBand
