-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltSecond
public import TwistBand.TiltZero
public import TwistBand.TiltFlip
public import TwistBand.TiltTests
public import TwistBand.TiltCoeff
public import TwistBand.TiltChange
public import TwistBand.PriceFirst
public import TwistBand.PriceSecond
public import TwistBand.PriceMiddle
public import TwistBand.PriceGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Joint Projected Division
variable {r d α δ σ M P e a b x h g τ z : ℝ} {p N : ℕ} {V H B : Trial}
    {L : ComplexPlane → ℂ}

/-- First application of the quoted division. We test the actual
Euler residual at all the retained centers before invoking it. -/
theorem divide_first (div : division_estimate p σ)
    (hσ : r ≤ σ) (hr : 8*d < r) (hd : 1000*δ < d) (hδ : 0 < δ)
    (hN : 1 ≤ N) (hP : P = size N δ) (hP0 : 2 ≤ P)
    (he : 0 < e) (he1 : e ≤ 1) (hy : 0 < b) (hτ : 0 ≤ τ)
    (ht : Real.exp (-δ*N) ≤ e)
    (hE : Regular α (r-δ) d 1 (Jet.E L V)) (hm : vanishes (Jet.E L V) α d)
    (hb : bounded α (r-δ) d 1 (Jet.E L V) e)
    (test : Tests L V α (r-8*δ) (d-4*δ) τ x (b*e^2) g N) :
    ∃ H, Regular α (r-13*δ) (d-13*δ) (1/2) H ∧
      (∀ t : ℂ, Function.Periodic (sectionAt H t) (period:ℂ)) ∧
      bounded α (r-13*δ) (d-13*δ) (1/2) H (P^p*(1+b)*e) ∧
      bounded α (r-13*δ) (d-13*δ) 1 (diff H + Jet.E L V) (P^p*(1+b)*e^2) := by
  have hle : d-δ ≤ d := by linarith
  have htst := first_test test (by linarith) hτ
    (by linarith : r-δ-10*δ ≤ r-8*δ) (by linarith : d-δ-3*δ ≤ d-4*δ)
  obtain ⟨hreg,hzero,hsize,hpole⟩ := negate (hE.shrink le_rfl hle)
    (fun t ht => hm t (ht.trans hle)) (hb.shrink le_rfl hle le_rfl) htst
  obtain ⟨H,hH,hper,hsmall,herr⟩ := div α (r-δ) (d-δ) δ 1 N
    (by linarith) (by linarith) (by linarith) hδ (by linarith) hN (Or.inl rfl)
    _ _ _ he (by positivity) hreg hzero hsize hpole
  obtain ⟨h1,h2⟩ := Price.one_bounds hP0 hy.le he he1 ht p
  rw [← hP] at hsmall herr
  rw [sub_neg_eq_add] at herr
  rw [show (1-1/2:ℝ) = 1/2 by norm_num] at hH hsmall
  exact ⟨H,hH.shrink (by linarith) (by linarith),hper,
    hsmall.shrink (by linarith) (by linarith) h1,herr.shrink (by linarith) (by linarith) h2⟩

theorem divide_second (div : division_estimate p σ)
    (hσ : r ≤ σ) (hr : 8*d < r) (hd : 1000*δ < d) (hδ : 0 < δ)
    (hN : 1 ≤ N) (hP : P = size N δ) (hP0 : 2 ≤ P)
    (he : 0 < e) (he1 : e ≤ 1) (hb : 0 < b) (hz : 0 < z)
    (ht : Real.exp (-δ*N) ≤ e)
    (hm : Middle α (r-15*δ) (d-15*δ) (skew L V) H B (b*e))
    (htest : resonantBound B α (d-18*δ) (r-25*δ) N (z*e^2)) :
    ∃ W, Joint.Field α (r-27*δ) (d-27*δ) W ∧
      bounded α (r-27*δ) (d-27*δ) 0 W (P^p*(b+z)*e) ∧
      bounded α (r-27*δ) (d-27*δ) (1/2) (diff W - B) (P^p*(b+z)*e^2) := by
  rw [show d-18*δ = d-15*δ-3*δ by ring,show r-25*δ = r-15*δ-10*δ by ring] at htest
  obtain ⟨W,hW,hper,hsmall,herr⟩ := div α (r-15*δ) (d-15*δ) δ (1/2) N
    (by linarith) (by linarith) (by linarith) hδ (by linarith) hN (Or.inr rfl)
    B (b*e) (z*e^2) (by positivity) (by positivity) hm.reg hm.mean hm.size htest
  obtain ⟨h1,h2⟩ := Price.two_bounds hP0 hb.le hz.le he he1 ht p
  rw [← hP] at hsmall herr
  rw [sub_self] at hW hsmall
  exact ⟨W,flat_field (hW.shrink (by linarith) (by linarith)) hper,
    hsmall.shrink (by linarith) (by linarith) h1,herr.shrink (by linarith) (by linarith) h2⟩

end Tilt

end TwistBand
