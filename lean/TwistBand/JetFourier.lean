-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Jet
public import TwistBand.UniformEdges
public import TwistBand.ShiftLaw

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Jet
open Joint Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ} {W : Trial} {x t : ℂ}
open Spectral in
theorem backward_transform {n : ℤ} {a : ℂ} {r : ℝ} (ha : |a.im| ≤ r)
    {f : Fn} (hf : AnalyticOnNhd ℂ f (strip r)) (hp : Function.Periodic f (period:ℂ)) :
    coefficient (fun x => backward f a x) n =
      (1-wave n (-a))*coefficient (fun x => f x) n := by
  let w : Fn := wave (-(n : ℝ))
  have hr : 0 ≤ r := (abs_nonneg a.im).trans ha
  have hw : Differentiable ℂ w := by
    unfold w wave
    fun_prop
  have hper : Function.Periodic w (period : ℂ) := by
    intro z
    have hone :
        Complex.exp (Complex.I * Complex.ofReal (-(n : ℝ)) * (period : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨-n, ?_⟩
      unfold period
      push_cast
      <;> ring
    simp only [w, wave, mul_add, Complex.exp_add, hone, mul_one]
  have hp' : Function.Periodic (fun z => f z * w z) (period : ℂ) := by
    intro z
    simp only [hp z, hper z]
  have hd : DifferentiableOn ℂ (fun z => f z * w z)
      {z : ℂ | z.im ∈ uIcc 0 (-a).im} := by
    intro z hz
    have hz' : z ∈ strip r := by
      change z.im ∈ uIcc 0 (-a).im at hz
      rw [Complex.neg_im, mem_uIcc] at hz
      change |z.im| ≤ r
      obtain ⟨hl, hu⟩ := abs_le.mp ha
      rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        apply abs_le.mpr <;> constructor <;> linarith
    exact ((hf z hz').differentiableAt.mul (hw z)).differentiableWithinAt
  have hi (b : ℂ) (hb : |b.im| ≤ r) :
      Phase.TraceInt (fun z => f (z - b) * w z) := by
    have hc : Continuous (fun x : ℝ => f ((x : ℂ) - b)) := by
      rw [continuous_iff_continuousAt]
      intro x
      have hx : (x : ℂ) - b ∈ strip r := by
        simpa [strip] using hb
      have ht : ContinuousAt (fun y : ℝ => (y : ℂ) - b) x := by
        fun_prop
      have hcomp (g : ℝ → ℂ) (hg : ContinuousAt g x)
          (hfg : ContinuousAt f (g x)) : ContinuousAt (f ∘ g) x :=
        hfg.comp hg
      exact hcomp (fun y : ℝ => (y : ℂ) - b) ht (hf _ hx).continuousAt
    unfold Phase.TraceInt
    exact (hc.mul (hw.continuous.comp Complex.continuous_ofReal)).intervalIntegrable _ _
  have hi₀ : Phase.TraceInt (fun z => f z * w z) := by
    simpa only [sub_zero] using hi 0 (by simpa using hr)
  have he (z : ℂ) : w z = wave n (-a) * w (z - a) := by
    simp only [w, wave, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    ring
  have hshift :
      Phase.phaseMean (fun z => f (z - a) * w z) =
        wave n (-a) * Phase.phaseMean (fun z => f z * w z) := by
    rw [← Phase.mean_back a (fun z => f z * w z) hp' hd,
      ← Phase.mean_const_mul]
    apply congrArg Phase.phaseMean
    funext z
    change f (z - a) * w z = wave n (-a) * (f (z - a) * w (z - a))
    rw [he z]
    ring
  have coef (u : Fn) :
      coefficient (fun x => u x) n =
        Phase.phaseMean (fun z => u z * w z) := by
    simp only [coefficient, Phase.phaseMean, w, div_eq_mul_inv, mul_comm]
  have hsplit :
      (fun z => backward f a z * w z) =
        (fun z => f z * w z) - (fun z => f (z - a) * w z) := by
    funext z
    exact sub_mul (f z) (f (z - a)) (w z)
  rw [coef (backward f a), coef f, hsplit, Phase.mean_sub hi₀ (hi a ha),
    hshift, sub_mul, one_mul]

end Jet

end TwistBand
