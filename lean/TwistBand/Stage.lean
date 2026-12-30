-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestSecond
public import TwistBand.NormOutput
public import TwistBand.ProjectReflectionBound
public import TwistBand.ProjectFlip
public import TwistBand.PatchAlgebra
public import TwistBand.MoveSub

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Projected Division Testing

/-- Analytic solution of the two regularized equations at a fixed stage.
J is the backward inverse, v the desired phase correction. -/
structure Divided (A R c J v : Trial) (α r d U F G T : ℝ) : Prop where
  first : Field α r d J
  mid : Field α r d (Normalize.adjust c A J)
  last : Field α r d v
  high : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → supBound (sectionAt v t) r U
  one : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d →
    rowBound 1 (backward (sectionAt J t) t + sectionAt R t) r F
  two : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d →
    rowBound 2 (sectionAt (increment v) t - sectionAt (Normalize.adjust c A J) t) r G
  delta : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → rowBound 2 (sectionAt (increment v) t) r T

variable {α d d' D β r w a b M x y g η τ : ℝ} {A R c J v : Trial} {K Q : ℕ}

theorem reflected_size {p : ℕ} {t : ℂ} (h : Field α r d A) (ht : ‖t-(α:ℂ)‖ ≤ d)
    (hb : rowBound p (sectionAt A t) r b) :
    rowBound p (sectionAt (reflection A) t) r b := by
  intro z hz
  rw [reflected_row h ht hz p]
  exact hb _ (by rwa [abs_neg])

theorem row_increase {p : ℕ} {f : Fn} {r' b' : ℝ} (h : rowBound p f r b)
    (hr : r' ≤ r) (hb : 0 ≤ b) (hb' : b ≤ b') : rowBound p f r' b' :=
  fun _ hz => (h _ (hz.trans hr)).trans (pow_le_pow_left₀ hb hb' p)

theorem im_le {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d) : |t.im| ≤ d := by
  simpa using (Complex.abs_im_le_norm (t-(α:ℂ))).trans ht

/-- First division and mean adjustment. The cut radius w is also the
margin in the exponential estimate, independently of the disk buffer. -/
theorem backward_stage (hs : Disk.Scale α Q) (hk : K ≤ Q)
    (hd : d ≤ Disk.width Q) (hη : 0 < η) (he : η ≤ 1)
    (hr : 0 < r) (hw : 0 < w) (hD : d+η/(Q:ℝ)^2 < D)
    (hβ : β < d-η/(Q:ℝ)^2) (hsmall : β ≤ w)
    (hA : Field α (r+w) D A) (hR : Field α (r+w) D R)
    (hzero : vanishes R α D)
    (hc : Field α (r+w) D c) (hh : Normalize.good α (r+w) D M c) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (h1 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 1 (sectionAt R t) (r+w) b)
    (h2 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ D → rowBound 2 (sectionAt A t) (r+w) a)
    (hp : resonantBound (reflection R) α d (r+w) (K*Q) y) :
    ∃ H I, let J := reflection (out w (K*Q) H)
           let B := Normalize.adjust c A J
           DivisionData (reflection R) H I α d η K Q ∧ Field α r β J ∧
           Field α r β B ∧ vanishes B α β ∧
           (∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ β →
             rowBound 2 (sectionAt B t) r (M*(2*(outputCost K Q η*b+a)))) ∧
           (∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ β →
             rowBound 1 (backward (sectionAt J t) t + sectionAt R t) r
               (errorCost w (K*Q) b K y)) := by
  have hQ := hs.pos
  have hbuf : 0 < η/(Q:ℝ)^2 := by positivity
  have hpos : 0 < r+w := by positivity
  have hw' : r ≤ r+w := le_add_of_nonneg_right hw.le
  have hdD : d < D := by linarith
  have hβd : β ≤ d := by linarith
  have hδD : d-η/(Q:ℝ)^2 ≤ D := by linarith
  have hβD := hβd.trans hdD.le
  have hf := reflect_field hR
  obtain ⟨H,I,data,hout,_,hest,_⟩ := Projected.inverse hs hk hd hη he hpos hw hD hf
  have hj := reflect_field hout
  obtain ⟨hm,hz,hn⟩ := Normalize.normalized hpos hβ hM
    (hc.shrink le_rfl hδD) (hA.shrink le_rfl hδD) hj (fun z hz => hh z ⟨hz.1,hz.2.trans hδD⟩)
  refine ⟨H,I,data,hj.shrink hw' hβ.le,hm.shrink hw' le_rfl,hz,?_,?_⟩
  · intro t ht v hv
    have hfirst := hest b hb (fun t ht => reflected_size hR ht (h1 t ht)) t (ht.trans hβ.le)
    have hsecond := reflected_size hout (ht.trans hβ.le) hfirst
    have hcost : 0 ≤ outputCost K Q η*b := by unfold outputCost; positivity
    exact hn t ht _ (row_subtract hcost ha
      (slice_analytic hj (ht.trans hβ.le)) (slice_analytic hA (ht.trans hβD))
      hsecond (h2 t (ht.trans hβD))) v (hv.trans hw')
  · intro t ht
    have hsub : r + |t.im| ≤ r+w := add_le_add le_rfl ((im_le ht).trans hsmall)
    have test : resonantBound (reflection R) α d r (K*Q) y :=
      fun n hn i hi _ hv => hp n hn i hi _ (hv.trans hw')
    have err := (inverse_error data hr.le hw hdD hf (reflected_zero hpos.le hR hzero)
      hy test hb (ht.trans hβd)).1
    exact back_error (hR.shrink hsub hβD) (hout.shrink hsub hβ.le) ht
      (err (reflected_size hR (ht.trans hβD) (h1 t (ht.trans hβD))))

end Joint

end TwistBand
