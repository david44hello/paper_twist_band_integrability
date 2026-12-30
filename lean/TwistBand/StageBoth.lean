-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Stage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Projected Division Testing

variable {α d d' D β r w a b M x y g η τ : ℝ} {A R c J v : Trial} {K Q : ℕ}

/-- Two divisions on one nested family of parameter disks. The scalar
requirements separate the analysis from the choice of scales. -/
theorem both_stages (hs : Disk.Scale α Q) (hk : K ≤ Q) (hK : 1 ≤ K)
    (hd : d ≤ Disk.width Q) (hη : 0 < η) (he : η ≤ 1)
    (hr : 0 < r) (hw : 0 < w) (hD : d+η/(Q:ℝ)^2 < D)
    (hβ : β < d-η/(Q:ℝ)^2) (hsmall : β ≤ w)
    (hd' : d'+η/(Q:ℝ)^2 < β) (ht : η/(Q:ℝ)^2 < τ)
    (hA : Field α (r+w+w) D A) (hR : Field α (r+w+w) D R)
    (hzero : vanishes R α D)
    (hc : Field α (r+w+w) D c) (hh : Normalize.good α (r+w+w) D M c) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (h1 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 1 (sectionAt R t) (r+w+w) b)
    (h2 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 2 (sectionAt A t) (r+w+w) a)
    (samples : Samples A R c α d (r+w+w) τ x y g K Q)
    {U F G T B i z : ℝ} (hB : M*(2*(outputCost K Q η*b+a)) = B)
    (hU : outputCost K Q η * B ≤ U)
    (hF : errorCost w (K*Q) b K y ≤ F)
    (hz : M*fullCost K Q η w x y g ≤ z)
    (hi : 2*errorCost w (K*Q) B K z ≤ i)
    (hG : i ≤ G) (hT : 2*(B+i) ≤ T) :
    ∃ J v, Divided A R c J v α r (d'-η/(Q:ℝ)^2) U F G T := by
  have hQ := hs.pos
  have hδ : 0 < η/(Q:ℝ)^2 := by positivity
  have hr' : 0 < r+w := by positivity
  have hrr : r ≤ r+w := le_add_of_nonneg_right hw.le
  have hrr' : r+w ≤ r+w+w := le_add_of_nonneg_right hw.le
  have hτ : 0 ≤ τ := (hδ.trans ht).le
  have hdD : d ≤ D := by linarith
  have hd'd : d' < d := by linarith
  have hd'β : d' ≤ β := by linarith
  have hβD : β ≤ D := by linarith
  have hfinal : d'-η/(Q:ℝ)^2 ≤ β := by linarith
  have hp := first_poles hs hd samples (by positivity) hτ hdD hR
  obtain ⟨H,I,data,hj,hm,hmz,hmb,herr⟩ :=
    backward_stage hs hk hd hη he hr' hw hD hβ hsmall hA hR hzero hc hh hM ha hb hy h1 h2 hp
  let J := reflection (out w (K*Q) H)
  let mid := Normalize.adjust c A J
  have hcost : 0 ≤ M * fullCost K Q η w x y g := by
    have hM0 := zero_le_one.trans hM
    unfold fullCost compareCost penalty
    positivity
  have hz0 := hcost.trans hz
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have hM0 := zero_le_one.trans hM
    unfold outputCost
    positivity
  have htest : resonantBound mid α d' r (K*Q) z := by
    have small : Normalize.good α (r+w) β M c := fun p hp =>
      hh p ⟨hp.1.trans hrr',hp.2.trans hβD⟩
    have ht' := second_poles data hK hw hr' ht hdD hd'd hd'β hy hx hg hR
      samples hp hM small hj hm hmz
    exact fun n hn j hj' v hv => (ht' n hn j hj' v (hv.trans hrr)).trans hz
  obtain ⟨N,P,next,hv,_,_,hsup⟩ :=
    Projected.inverse hs hk (hd'd.le.trans hd) hη he hr' hw hd' hm
  rw [hB] at hmb
  have hF0 : 0 ≤ errorCost w (K*Q) b K y := by unfold errorCost subtractionBound; positivity
  have hi0 : 0 ≤ 2*errorCost w (K*Q) B K z := by unfold errorCost subtractionBound; positivity
  have hi' := hi0.trans hi
  let v := out w (K*Q) N
  have err (t : ℂ) (ht' : ‖t-(α:ℂ)‖ ≤ d'-η/(Q:ℝ)^2) :
      rowBound 2 (sectionAt (increment v) t - sectionAt mid t) r i := by
    have hle := ht'.trans (sub_le_self d' hδ.le)
    exact row_increase ((inverse_error next hr.le hw (by linarith : d' < β)
      hm hmz hz0 htest hB0 hle).2 (hmb t (ht'.trans hfinal))) le_rfl hi0 hi
  refine ⟨J,v,hj.shrink hrr hfinal,hm.shrink hrr hfinal,hv.shrink hrr le_rfl,?_,?_,?_,?_⟩
  · intro t ht' u hu
    exact (hsup B hB0 hmb t ht' u (le_trans hu hrr)).trans hU
  · intro t ht'
    exact row_increase (herr t (ht'.trans hfinal)) hrr hF0 hF
  · intro t ht'
    exact row_increase (err t ht') le_rfl hi' hG
  · intro t ht'
    have hmi := ht'.trans hfinal
    have hiA : Field α r (d'-η/(Q:ℝ)^2) (increment v) := by
      have hδ' := (norm_nonneg _).trans ht'
      exact raw_delta hv hδ' (by linarith)
    have hmA := slice_analytic (hm.shrink hrr le_rfl) hmi
    have heA : ContinuousOn (sectionAt (increment v) t - sectionAt mid t) (strip r) :=
      (slice_analytic hiA ht').continuousOn.sub hmA.continuousOn
    have hb' : rowBound 2 (sectionAt mid t) r B := fun _ hy => hmb _ hmi _ (hy.trans hrr)
    have hsum := row_sum hB0 hi' hmA.continuousOn heA hb' (err _ ht')
    rw [add_comm,sub_add_cancel] at hsum
    exact row_increase hsum le_rfl (by positivity) hT

end Joint

end TwistBand
