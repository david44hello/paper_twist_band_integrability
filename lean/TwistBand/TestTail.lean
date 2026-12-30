-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestPolynomialId
public import TwistBand.TestReflectPoly
public import TwistBand.TestSubtractMean
public import TwistBand.TestL2Add
public import TwistBand.ColumnBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division Joint

def fullCost (K Q : ℕ) (η w x b g : ℝ) :=
  2*(compareCost K Q η x b + 3 * Real.exp (-w*(K*Q : ℕ)) * (2*g))

/-- The first inverse compared to the centered local flux.  Projection
of a nonzero average would make the comparison false at frequency zero. -/
theorem compare_full {r w x b g η : ℝ} {K Q : ℕ} {H : Modes} {G : Trial} {t : ℂ}
    (hr : 0 < r) (hw : 0 < w) (hη : 0 < η)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (ha : AnalyticOnNhd ℂ (sectionAt G t) (strip (r+w)))
    (hp : Function.Periodic (sectionAt G t) (period:ℂ))
    (hG : rowBound 2 (sectionAt G t) (r+w) g)
    (hn : rowBound 2 (polynomial (K*Q) (fun n =>
       factor w (K*Q) n * (reflectedModes H n t - coeffs G n t))) r (compareCost K Q η x b)) :
    rowBound 2 (sectionAt (reflection (out w (K*Q) H)) t - zeroMeanPart (sectionAt G t))
      r (fullCost K Q η w x b g) := by
  let f := zeroMeanPart (sectionAt G t)
  let p := Poisson.project w (K*Q) f
  let u := sectionAt (reflection (out w (K*Q) H)) t
  have hpos : 0 < r+w := by positivity
  obtain ⟨hmean,hs,hcoeff⟩ := strip_center hpos ha hp hg hG
  have hz : coefficient (row f 0) 0 = 0 := by
    change (∫ z in (0:ℝ)..period, f z) = 0 at hmean
    simpa [coefficient,row,wave] using congrArg (fun a : ℂ => a/(period:ℂ)) hmean
  have hid : u - p = polynomial (K*Q) (fun n =>
       factor w (K*Q) n * (reflectedModes H n t - coeffs G n t)) := by
    refine (polynomial_diff (v:=0) hz poly_flip hw t).trans ?_
    funext z
    apply Finset.sum_congr rfl
    intro n hn
    have hf : coefficient (row f 0) n = coeffs G n t := by
      refine (hcoeff _ (retained_mode hn).1.1).trans ?_
      apply congrArg (fun f : ℝ → ℂ => coefficient f n)
      funext y
      simp [row,sectionAt]
    simp only [hf,reflectedModes]
  have hfa : AnalyticOnNhd ℂ f (strip (r+w)) :=
    fun z hz => (ha z hz).sub analyticAt_const
  have hfp : Function.Periodic f (period:ℂ) := by
    intro z
    unfold f zeroMeanPart
    rw [hp z]
  have htail := Poisson.tail (Or.inr rfl) hw (by positivity : 0 ≤ 2*g) hfa hfp hs (K*Q)
  have hsmall : rowBound 2 (p-f) r (3 * Real.exp (-w*(K*Q : ℕ)) * (2*g)) := by
    rw [← neg_sub]
    intro v hv
    simpa only [rowPower,Pi.neg_apply,norm_neg] using htail v hv
  have hcont : ContinuousOn (u-p) (strip r) := by
    rw [hid]
    apply Continuous.continuousOn
    unfold polynomial wave
    fun_prop
  have hcont' : ContinuousOn (p-f) (strip r) :=
    ((Poisson.projected_laws _ _ _).1.continuousOn.mono (subset_univ _)).sub
      (hfa.continuousOn.mono (fun _ hz => le_trans hz (le_add_of_nonneg_right hw.le)))
  have hcost : 0 ≤ compareCost K Q η x b := by unfold compareCost penalty; positivity
  rw [← hid] at hn
  have hh := row_sum hcost (by positivity : 0 ≤ 3*Real.exp (-w*(K*Q:ℕ))*(2*g))
    hcont hcont' hn hsmall
  rw [sub_add_sub_cancel] at hh
  exact hh

end Testing

end TwistBand
