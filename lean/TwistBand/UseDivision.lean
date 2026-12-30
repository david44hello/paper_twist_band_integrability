-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood
public import TwistBand.SlabUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

private lemma division_target_localize {b : ℝ} (hb : 0 ≤ b)
    (c A H : Fn) {z : ℂ} (hz : z ∈ strip b) :
    Phase.divisionTarget (localize b c) A H z =
      Phase.divisionTarget c A H z := by
  have hmean (f : Fn) :
      Phase.phaseMean (f / localize b c) = Phase.phaseMean (f / c) := by
    unfold Phase.phaseMean
    simp only [Pi.div_apply, localize_real hb]
  unfold Phase.divisionTarget Phase.divisionQuotient Phase.divisionConstant
  rw [hmean, hmean, localize_eq c hz]

private lemma division_backward_continuous {f : Fn}
    (ha : 0 < a) (ht : |t.im| ≤ a/16)
    (hf : AnalyticOnNhd ℂ f (strip (r+a))) :
    ContinuousOn (backward f t) (strip r) := by
  have hc : ContinuousOn f (strip (r+a)) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hsub : strip r ⊆ strip (r+a) := by
    intro z hz
    change |z.im| ≤ r at hz
    change |z.im| ≤ r+a
    exact hz.trans (le_add_of_nonneg_right ha.le)
  have hmap : MapsTo (fun z : ℂ => z-t) (strip r) (strip (r+a)) := by
    intro z hz
    change |z.im| ≤ r at hz
    change |(z-t).im| ≤ r+a
    rw [Complex.sub_im, sub_eq_add_neg]
    apply le_trans (abs_add_le _ _)
    rw [abs_neg]
    exact add_le_add hz (by linarith only [ha, ht])
  have htrans : ContinuousOn (fun z : ℂ => z-t) (strip r) :=
    (continuous_id.sub continuous_const).continuousOn
  exact (hc.mono hsub).sub (hc.comp htrans hmap)

theorem division_control (h : Slab.Data (phaseAt L V A R w t) Ω r a s e M k)
    (hr : r+a ≤ r')
    (hH : AnalyticOnNhd ℂ (sectionAt H t) (strip (r+a)))
    (hB : AnalyticOnNhd ℂ (sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t) (strip r))
    (h1 : rowBound 1 (backward (sectionAt H t) t + sectionAt R t) r (k*s^3*e^2))
    (h2 : rowBound 2 (sectionAt (increment w) t -
      sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t) r (k*s^2*e^2))
    (hv : |v| ≤ r) :
    Phase.Step.DivisionBounds (phaseAt L V A R w t) (sectionAt H t)
      (Phase.horizontalRow v) s e (Slab.cost M k s a) := by
  let p := phaseAt L V A R w t
  have ha := h.ha
  have hs := h.hs
  have he := h.he
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.hk
  obtain ⟨_, _, _, hprod, _, _, hfour⟩ :=
    Slab.factors h.hm h.hk h.ha h.ha1
  have hkc : k ≤ Slab.cost M k s a := by
    linarith only [hk, hfour]
  have hmc : M ≤ Slab.cost M k s a := by
    have hm : 0 ≤ M := zero_le_one.trans h.hm
    have hmul := mul_le_mul_of_nonneg_left h.hk hm
    linarith only [hmul, hprod]
  have hwide (n : ℝ) (hn : 0 ≤ n) : strip r ⊆ strip (r+n*a) := by
    intro z hz
    change |z.im| ≤ r at hz
    change |z.im| ≤ r+n*a
    exact hz.trans (le_add_of_nonneg_right (mul_nonneg hn ha.le))
  have hrr : r ≤ r' := (le_add_of_nonneg_right ha.le).trans hr
  have hr' : 0 ≤ r' := h.hr.le.trans hrr
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [horizontal_support hv] with z hz
    exact (h.coef.2 z (hwide 6 (by norm_num) hz)).trans hmc
  · have hback : ContinuousOn (backward (sectionAt H t) t) (strip r) :=
      division_backward_continuous ha h.shift hH
    have hrest : ContinuousOn (sectionAt R t) (strip r) := by
      intro z hz
      exact (h.rest.1 z (hwide 6 (by norm_num) hz)).continuousAt.continuousWithinAt
    have hc : ContinuousOn (backward (sectionAt H t) t + sectionAt R t)
        (strip r) := hback.add hrest
    have hone := row_one_of_bound hc hv h1
    exact hone.weaken
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkc (pow_nonneg hs.le 3)) (sq_nonneg e))
  · have hi : ContinuousOn (sectionAt (increment w) t) (strip r) := by
      change ContinuousOn (Phase.delta p.t p.w) (strip r)
      rw [← p.D_same rfl]
      intro z hz
      exact (h.diff.1 z (hwide 4 (by norm_num) hz)).continuousAt.continuousWithinAt
    have hcB : ContinuousOn
        (sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t) (strip r) :=
      fun z hz => (hB z hz).continuousAt.continuousWithinAt
    have hc : ContinuousOn (sectionAt (increment w) t -
        sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t) (strip r) :=
      hi.sub hcB
    have htwo := row_two_of_bound hc hv
      (show 0 < k*s^2*e^2 by positivity) h2
    refine Phase.LTwo.weaken (Phase.LTwo.mono htwo ?_) ?_
    · filter_upwards [horizontal_support hv] with z hz
      have hz' : z ∈ strip r' := (show |z.im| ≤ r from hz).trans hrr
      have hadj :
          sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t z =
            p.B (sectionAt H t) z := by
        first
        | apply cut_agreement <;> assumption
        | symm
          apply cut_agreement <;> assumption
        | exact division_target_localize hr' p.a p.A (sectionAt H t) hz'
      change ‖p.D z - p.B (sectionAt H t) z‖ ≤
        ‖Phase.delta p.t p.w z -
          sectionAt (Normalize.adjust (cut r' (coeffAt L V)) A H) t z‖
      rw [p.D_same rfl, hadj] <;> exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkc (sq_nonneg s)) (sq_nonneg e)

end Joint

end TwistBand
