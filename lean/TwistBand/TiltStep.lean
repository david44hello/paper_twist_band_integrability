-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltBuild
public import TwistBand.PatchReference

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Price
variable {r d r' d' α δ σ M P e Y : ℝ} {p N : ℕ} {V : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}

set_option maxHeartbeats 1300000 in
/-- Uniform step on the interior domains. All estimates on the new lift
use a bound for the first spatial derivative of the old lift only. -/
theorem step_on_boxes (div : division_estimate p σ) (gen : Generating F U Ω L)
    (leaves : ∀ c ∈ S, InvariantGraph F (γ c))
    (h : Patch L Ω γ S V α r d δ M)
    (hσ : r ≤ σ) (hr : 8*d < r) (hd : 1000*δ < d) (hδ : 0 < δ) (hd1 : d ≤ 1)
    (hr' : r' ≤ r-32*δ) (hd' : d' ≤ d-32*δ)
    (hN : 1 ≤ N) (hP : P = size N δ)
    (he : 0 < e) (ht : Real.exp (-δ*N) ≤ e)
    (hcost : total p M P ≤ Y) (hY : Y*e ≤ 1) (hsmall : Joint.small L α r d e V) :
    ∃ W, Shape α r' d' W ∧ change α r' d' (Y*e) V W ∧ Joint.small L α r' d' (Y*e^2) W := by
  have hM := h.size
  obtain ⟨hP0,hn,hδP⟩ := count_size hN hδ hP
  obtain ⟨hJ,hk,_,_,_,_,_,_,hu,hz⟩ := positive_costs hM hP0 p
  obtain ⟨he1,h1,h2,htiny,hx,hc,her⟩ := absorb hP0 hM he (zero_le_one.trans hJ)
    (zero_le_one.trans hk) hu.le hz.le hcost hY
  have htest := test_data gen leaves h hsmall he hr hd hδ hd1 hP0 hn hδP h1 h2 htiny
  have hd0 : 0 < d := by linarith only [hd,hδ]
  have hE := euler_regular gen h hδ.le hd0.le (sub_lt_self r hδ)
  have hm := euler_means gen h hδ.le hd0 (by linarith only [hd0,hr])
  have hb := error_bound hsmall (sub_le_self r hδ.le) le_rfl
  obtain ⟨hA,hg⟩ := skew_regular gen h hδ.le hd0.le (sub_lt_self r hδ)
  obtain ⟨W,H,B,hsol⟩ := build_update div hσ hr hd hδ hN hP hP0 he he1 hM ht hE hm hb hA hg htest
  obtain ⟨hfit,hchange,hout⟩ := update_price hP0 hM he hu.le hδ hδP hx hc her
  obtain ⟨hw,hmv,hsize⟩ := change_estimate gen
    (h.shrink le_rfl (by linarith only [hδ] : d-32*δ ≤ d))
    (by linarith only [hδ] : r-32*δ+4*δ ≤ r) hδ (by linarith only [hd,hd1,hδ])
    (mul_pos hu he).le hfit he.le (mul_pos hu (sq_pos_of_pos he)).le hsol
  have sub : closedBox α r' d' ⊆ closedBox α (r-32*δ) (d-32*δ) :=
    fun _ hz => ⟨hz.1.trans hr',hz.2.trans hd'⟩
  refine ⟨reparam V W,hw.shrink hr' hd',?_,?_⟩
  · intro z hz
    exact ⟨(hmv z (sub hz)).1.trans hchange,(hmv z (sub hz)).2.trans hchange⟩
  · intro z hz hs
    exact (hsize z (sub hz) (hs.trans hr')).trans hout

end Tilt

end TwistBand
