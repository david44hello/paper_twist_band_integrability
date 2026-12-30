-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectEOne
public import TwistBand.ProjectETwo
public import TwistBand.ProjectError
public import TwistBand.ProjectInterpolation
public import TwistBand.ProjectSlice
public import TwistBand.ProjectedOutput

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Division Disk Spectral

def subtractionBound (K : ℕ) (c : ℝ) := (16*K+1:ℝ)*(2*K+1)*c

def errorCost (w : ℝ) (N : ℕ) (b : ℝ) (K : ℕ) (c : ℝ) :=
  3 * Real.exp (-w*N) * b + subtractionBound K c

variable {A : Trial} {H : Modes} {I : ℤ → ℂ} {K Q : ℕ} {α d r D η w b c : ℝ}

theorem inverse_error (h : DivisionData A H I α d η K Q)
    (hr : 0 ≤ r) (hw : 0 < w) (hd : d < D)
    (ha : Joint.Field α (r+w) D A) (hm : vanishes A α D)
    (hc : 0 ≤ c) (hres : resonantBound A α d r (K*Q) c)
    (hb : 0 ≤ b) {t : ℂ} (ht : ‖t-(α:ℂ)‖ ≤ d) :
    let f := Joint.sectionAt A t
    let g := Phase.delta t (Joint.sectionAt (out w (K*Q) H) t) - f
    (rowBound 1 f (r+w) b → rowBound 1 g r (errorCost w (K*Q) b K c)) ∧
    (rowBound 2 f (r+w) b → rowBound 2 g r (2 * errorCost w (K*Q) b K c)) := by
  have sub : Joint.closedBox α r D ⊆ Joint.closedBox α (r+w) D :=
    fun _ hz => ⟨hz.1.trans (le_add_of_nonneg_right hw.le),hz.2⟩
  have ha' : Joint.Field α r D A :=
    ⟨ha.analytic.mono sub,ha.per,fun _ hz => ha.real _ (sub hz)⟩
  have hI := interpolant h hr hd ha' hw hc hres
  have hin := ht.trans hd.le
  have hi := slice_analytic ha hin
  have hp := ha.per t hin
  have hcon : ContinuousOn (Joint.sectionAt A t - Poisson.project w (K*Q) (Joint.sectionAt A t))
      (strip r) :=
    (slice_analytic ha' hin).continuousOn.sub
      ((Poisson.projected_laws w (K*Q) _).1.continuousOn.mono (subset_univ _))
  have hval : ContinuousOn (values w (K*Q) I) (strip r) := by
    unfold values polynomial
    apply Continuous.continuousOn
    unfold wave
    fun_prop
  dsimp only
  rw [defect_eq h ht (hm t hin) w]
  constructor
  · intro h1
    exact one_perturbation hcon hval (Poisson.tail (Or.inl rfl) hw hb hi hp h1 _) hI
  · intro h2
    have he := Poisson.tail (Or.inr rfl) hw hb hi hp h2 (K*Q)
    have bound := two_perturbation hcon hval (by positivity : 0 ≤ 3*Real.exp (-w*(K*Q:ℕ))*b)
      (by positivity : 0 ≤ (16*K+1:ℝ)*(2*K+1)*c) he hI
    exact bound

end Projected

end TwistBand
