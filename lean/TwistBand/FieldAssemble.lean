-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.FieldCut
public import TwistBand.FieldMeanR
public import TwistBand.FieldDifference
public import TwistBand.FieldSlope
public import TwistBand.PhaseNormBridge

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma assemble_section_continuous {α a d : ℝ} {F : Trial}
    (hf : Field α a d F) {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d) :
    ContinuousOn (sectionAt F t) (strip a) := by
  have hc : ContinuousOn (Function.uncurry F) (closedBox α a d) :=
    fun z hz => (hf.analytic z hz).continuousAt.continuousWithinAt
  have hi : Continuous (fun y : ℂ => (y,t)) := by
    fun_prop
  have hm : MapsTo (fun y : ℂ => (y,t)) (strip a) (closedBox α a d) := by
    intro y hy
    exact ⟨hy, ht⟩
  exact hc.comp hi.continuousOn hm

theorem assemble_pair {L : ComplexPlane → ℂ} {α r d a s e : ℝ} {V A : Trial}
    (hd : 0 < d) (ha : d < a) (har : a+d < r) (h : Shape α r d V)
    (hf : Raw α r d A) (hr : Raw α r d (defect L V A))
    (he : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → MeanZero (euler L (sectionAt V t) t))
    (hb : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∀ v : ℝ, |v| ≤ a →
           Phase.LTwo (Phase.horizontalRow v) (sectionAt A t) (s^2*e) ∧
           Phase.LOne (Phase.horizontalRow v) (sectionAt (defect L V A) t) (s^3*e)) :
    Errors L α a d s e V (cut r A) (cut r (defect L V A)) := by
  have ha' : a < r := by linarith
  have hsub : closedBox α a d ⊆ closedBox α r d := by
    intro z hz
    exact ⟨le_trans hz.1 ha'.le, hz.2⟩
  have hV : Shape α a d V := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact h.analytic z (hsub hz)
    · intro z hz
      exact h.degree z (hsub hz)
    · intro z hz
      exact h.real z (hsub hz)
  obtain ⟨hA, hAeq⟩ := local_field ha' hf
  obtain ⟨hR, hReq⟩ := local_field ha' hr
  have heq : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → ∀ y : ℂ, |y.im| ≤ a →
      euler L (sectionAt V t) t y =
        backward (sectionAt (cut r A) t) t y + cut r (defect L V A) y t := by
    intro t ht y hy
    have him : |t.im| ≤ d := by
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        (Complex.abs_im_le_norm (t - (α : ℂ))).trans ht
    have hy' : |y.im| ≤ r := hy.trans ha'.le
    have hshift : |(y-t).im| ≤ r := by
      rw [Complex.sub_im]
      obtain ⟨hyl, hyu⟩ := abs_le.mp hy
      obtain ⟨htl, htu⟩ := abs_le.mp him
      apply abs_le.mpr
      constructor <;> linarith
    have hAy : cut r A y t = A y t :=
      hAeq (y,t) ⟨hy', ht⟩
    have hAm : cut r A (y-t) t = A (y-t) t :=
      hAeq (y-t,t) ⟨hshift, ht⟩
    have hRy : cut r (defect L V A) y t = defect L V A y t :=
      hReq (y,t) ⟨hy', ht⟩
    have hback : backward (sectionAt (cut r A) t) t y =
        backward (sectionAt A t) t y := by
      change cut r A y t - cut r A (y-t) t = A y t - A (y-t) t
      rw [hAy, hAm]
    rw [hback, hRy, defect, add_comm, sub_add_cancel]
  refine ⟨hV, hA, hR, ?_, ?_, ?_, ?_⟩
  · intro z hz _
    exact heq z.2 hz.2 z.1 hz.1
  · refine defect_zero hd ha hA hR he ?_
    intro t ht x
    apply heq t ht (x : ℂ)
    simpa only [Complex.ofReal_im, abs_zero] using (hd.trans ha).le
  · intro t ht
    refine row_two_to_bound (g := sectionAt A t)
      (assemble_section_continuous hA ht) ?_ ?_
    · intro y hy
      exact hAeq (y,t) (hsub ⟨hy, ht⟩)
    · intro v hv
      exact (hb t ht v hv).1
  · intro t ht
    refine row_one_to_bound (g := sectionAt (defect L V A) t)
      (assemble_section_continuous hR ht) ?_ ?_
    · intro y hy
      exact hReq (y,t) (hsub ⟨hy, ht⟩)
    · intro v hv
      exact (hb t ht v hv).2

end Joint

end TwistBand
