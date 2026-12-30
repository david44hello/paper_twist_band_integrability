-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSolve
public import TwistBand.PriceTaylor
public import TwistBand.PriceBound
public import TwistBand.PriceGrowth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Division Price
variable {r d α δ σ M P e Y : ℝ} {p N : ℕ} {V H B W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {γ : ℝ → ℝ → ℝ} {S : Set ℝ}

set_option maxHeartbeats 1300000 in
theorem build_update (div : division_estimate p σ)
    (hσ : r ≤ σ) (hr : 8*d < r) (hd : 1000*δ < d) (hδ : 0 < δ)
    (hN : 1 ≤ N) (hP : P = size N δ) (hP0 : 2 ≤ P)
    (he : 0 < e) (he1 : e ≤ 1) (hM : 1 ≤ M)
    (ht : Real.exp (-δ*N) ≤ e)
    (hE : Regular α (r-δ) d 1 (Jet.E L V)) (hm : vanishes (Jet.E L V) α d)
    (hb : bounded α (r-δ) d 1 (Jet.E L V) e)
    (hc : Regular α (r-δ) d (1/2) (skew L V))
    (hg : ∀ z ∈ box α (r-δ) d (1/2), GoodValue M⁻¹ M (skew L V z.1 z.2))
    (test : Tests L V α (r-8*δ) (d-4*δ) (disk P)
      (second M P*e^2) (third M P*e^2) (flux M P*e) N) :
    ∃ W H B, Update L V W H B α (r-32*δ) (d-32*δ) δ M e
      (two p M P*e) (one p M P*e^2) (two p M P*e^2) := by
  obtain ⟨_,hn,hδP⟩ := count_size hN hδ hP
  obtain ⟨_,hbd,hτ,hτ',_⟩ := local_fit (e:=e) hP0 hδ hδP
  obtain ⟨_,_,hx,hy,hf,h1,h2,h3,_,_⟩ := positive_costs hM hP0 p
  obtain ⟨H,hH,hper,hhigh,herr⟩ := divide_first div hσ hr hd hδ hN hP hP0
    he he1 hy hτ.le ht hE hm hb test
  have hco : Regular α (r-13*δ) (d-13*δ) (1/2) (skew L V) :=
    hc.shrink (by linarith) (by linarith)
  have hgo (z : ComplexPlane) (hz : z ∈ box α (r-13*δ) (d-13*δ) (1/2)) :=
    hg z ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  have hhigh' : bounded α (r-13*δ) (d-13*δ) (1/2) H (one p M P*e) := hhigh
  have herr' : bounded α (r-13*δ) (d-13*δ) 1 (diff H + Jet.E L V) (one p M P*e^2) := herr
  obtain ⟨B,hB⟩ := middle (r':=r-15*δ) (d':=d-15*δ)
    (by linarith) (by linarith) (by linarith) (by linarith) hM
    (mul_pos h1 he).le hco hH hper hgo hhigh'
  rw [balance_price] at hB
  have hgb (z : ComplexPlane) (hz : z ∈ box α (r-15*δ) (d-15*δ) (1/2)) :=
    hg z ⟨hz.1.trans (by linarith),hz.2.trans (by linarith)⟩
  have htest := second_test (r:=r-25*δ) (d:=d-18*δ)
    hδ (by linarith) hτ (mul_pos hx (sq_pos_of_pos he)).le (mul_pos hy (sq_pos_of_pos he)).le
    (mul_pos hf he).le (mul_pos h1 he).le (mul_pos h1 (sq_pos_of_pos he)).le
    (by linarith) (by linarith only [hbd,hτ',hδ]) (by linarith) (by linarith)
    (by linarith only [hbd,hτ',hδ]) (by linarith)
    test hH hper hhigh' herr' hM hgb hB (test_price hP0 hn hx.le hy.le hf.le h1.le hM he ht)
  obtain ⟨W,hW,hsize,hdiv⟩ := divide_second div hσ hr hd hδ hN hP hP0 he he1 h2 h3 ht hB htest
  have hrc : r-32*δ+2*δ ≤ r-δ := by linarith
  have hdc : d-32*δ ≤ d := by linarith
  have hru : r-32*δ+2*δ ≤ r-27*δ := by linarith
  have hdu : d-32*δ ≤ d-27*δ := by linarith
  have hcb : bounded α (r-δ) d (1/2) (skew L V) M := fun z hz => (hg _ hz).2.1
  refine ⟨W,H,B,hE.shrink hrc hdc,hb.shrink hrc hdc le_rfl,
    hc.shrink hrc hdc,hcb.shrink hrc hdc le_rfl,
    hW.shrink hru hdu,hsize.shrink hru hdu le_rfl,?_,
    herr'.shrink (by linarith) (by linarith) le_rfl,
    hdiv.shrink (by linarith) hdu le_rfl⟩
  intro t ht'
  obtain ⟨k,hk⟩ := hB.eqn t (ht'.trans (by linarith))
  exact ⟨k,fun y hy => hk y ⟨hy.1.trans (by linarith),hy.2.trans (by linarith)⟩⟩

end Tilt

end TwistBand
