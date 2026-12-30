-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestCenters
public import TwistBand.NormEnergy
public import TwistBand.NormDifference
public import TwistBand.NormPole

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Division Spectral Joint Disk

variable {α d d' D dB r τ x b g η w M : ℝ} {K Q q : ℕ} {i n : ℤ}
  {A R c G X Y E : Trial} {f : Fn} {H : Modes} {I : ℤ → ℂ}

theorem balanced_comparison {a b' : ℝ} {J : Trial}
    (hr : 0 < r) (hw : 0 < w) (hM : 1 ≤ M) (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (hc : Normalize.good α r dB M c)
    (hB : Joint.Field α r dB (Normalize.adjust c A J))
    (hz : vanishes (Normalize.adjust c A J) α dB)
    (ha : ‖(a:ℂ)-(α:ℂ)‖ ≤ dB)
    (hj : Joint.Field α r dB J)
    (hs : Sample A R c G X Y E f a (r+w) τ x b' g)
    (he : rowBound 2 (sectionAt J a - zeroMeanPart (sectionAt G a)) r b)
    (hn : wave n a = 1) {v : ℝ} (hv : |v| ≤ r) :
    ‖atHeight v (coeffs (Normalize.adjust c A J)) n a‖ ≤ M*b := by
  let B := Normalize.adjust c A J
  have hsub : strip r ⊆ strip (r+w) := fun _ hy =>
    le_trans hy (le_add_of_nonneg_right hw.le)
  have hphase : StripFunction r f := ⟨hs.phase.1.mono hsub,hs.phase.2.1,
    fun y hy => hs.phase.2.2 y (hsub hy)⟩
  have hba := slice_analytic hB ha
  have hbp := hB.per _ ha
  obtain ⟨hm,hq,hp⟩ := Normalize.difference_zero (a:=a) hr hphase hba hbp (hz _ ha)
  have hga := (slice_analytic hs.flux (show ‖(a:ℂ)-(a:ℂ)‖ ≤ τ by simpa using hτ)).mono hsub
  have hfa : AnalyticOnNhd ℂ (sectionAt J a - zeroMeanPart (sectionAt G a)) (strip r) :=
    fun y hy => (slice_analytic hj ha y hy).sub ((hga y hy).sub analyticAt_const)
  let C := Normalize.constant c A J a - coefficient (row (sectionAt G a) 0) 0
  have heq (y : ℂ) (hy : y ∈ strip r) :
      sectionAt c a y * (sectionAt B a - Phase.delta a f) y =
        (sectionAt J a - zeroMeanPart (sectionAt G a)) y + C := by
    have heq := Normalize.equilibrium (A:=A) (H:=J) hM hc (y,a) ⟨hy,ha⟩
    simp only [Pi.sub_apply, zeroMeanPart,sectionAt,B,C,hs.identity y (hsub hy)]
    change A y a + c y a * Normalize.adjust c A J y a = J y a + Normalize.constant c A J a at heq
    linear_combination heq
  have hbound := Normalize.energy (a:=sectionAt c a) hr hM hfa hq hp hm
    (fun y hy => (hc (y,a) ⟨hy,ha⟩).1) heq he
  exact Normalize.pole_coefficient hr hphase hn hba hbp
    (mul_nonneg (zero_le_one.trans hM) hb) hbound hv

theorem second_poles (data : DivisionData (reflection R) H I α d η K Q)
    (hK : 1 ≤ K) (hw : 0 < w) (hr : 0 < r) (ht : η/(Q:ℝ)^2 < τ)
    (hd : d ≤ D) (hd' : d' < d) (hdB : d' ≤ dB)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hg : 0 ≤ g) (hR : Joint.Field α (r+w) D R)
    (h : Samples A R c α d (r+w) τ x b g K Q)
    (hsub : resonantBound (reflection R) α d (r+w) (K*Q) b)
    (hM : 1 ≤ M) (hc : Normalize.good α r dB M c)
    (hj : Joint.Field α r dB (reflection (out w (K*Q) H)))
    (hB : Joint.Field α r dB (Normalize.adjust c A (reflection (out w (K*Q) H))))
    (hz : vanishes (Normalize.adjust c A (reflection (out w (K*Q) H))) α dB) :
    resonantBound (Normalize.adjust c A (reflection (out w (K*Q) H))) α d' r (K*Q)
      (M*fullCost K Q η w x b g) := by
  intro n hn i hi v hv
  obtain ⟨q,j,hq,hq',he,G,X,Y,E,f,z⟩ := get_sample data.scale data.top h hn (hi.trans hd'.le)
  have hres := center_wave (retained_mode hn).1.1 i
  rw [he] at hi hres ⊢
  have hη := data.margin
  have hQ := data.scale.pos
  have hτ := lt_trans (show 0 < η/(Q:ℝ)^2 by positivity) ht
  have ha : ‖(center q j:ℂ)-(α:ℂ)‖ ≤ dB := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hi.trans hdB
  have hg' := flux_comparison data hK hw hr ht hd hq hq' (hi.trans_lt hd') hb hx hg hR z hsub
  have hcost : 0 ≤ fullCost K Q η w x b g := by unfold fullCost compareCost penalty; positivity
  exact balanced_comparison hr hw hM hτ.le hcost hc hB hz ha hj z hg' hres hv

end Testing

end TwistBand
