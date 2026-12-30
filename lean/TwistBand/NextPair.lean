-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TrialLimit
public import TwistBand.StepSchedule

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed
open scoped ComplexConjugate

private lemma next_strip_sub {r : ℝ} {f g : Fn}
    (hf : StripFunction r f) (hg : StripFunction r g) :
    StripFunction r (f - g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact (hf.1 z hz).sub (hg.1 z hz)
  · intro z
    simp only [Pi.sub_apply, hf.2.1 z, hg.2.1 z]
  · intro z hz
    simp only [Pi.sub_apply, hf.2.2 z hz, hg.2.2 z hz, map_sub]

private lemma next_strip_back {r : ℝ} {X : Fn}
    (hx : StripFunction r X) (α : ℝ) :
    StripFunction r (Phase.back α X) := by
  have hs : ∀ z ∈ strip r, z - (α : ℂ) ∈ strip r := by
    intro z hz
    simpa [strip] using hz
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    let T : Fn := fun w => w - (α : ℂ)
    have ht : AnalyticAt ℂ T z :=
      analyticAt_id.sub analyticAt_const
    have hxt : AnalyticAt ℂ X (T z) :=
      hx.1 _ (hs z hz)
    change AnalyticAt ℂ (X ∘ T) z
    exact hxt.comp ht
  · intro z
    unfold Phase.back
    rw [show z + (period : ℂ) - (α : ℂ) =
      z - (α : ℂ) + (period : ℂ) by ring]
    exact hx.2.1 (z - (α : ℂ))
  · intro z hz
    simpa [Phase.back] using hx.2.2 _ (hs z hz)

private lemma next_traceInt {r : ℝ} {f : Fn}
    (hr : 0 < r) (hf : StripFunction r f) :
    Phase.TraceInt f := by
  have hc : Continuous (fun x : ℝ => f (x : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hx : (x : ℂ) ∈ strip r := by
      simpa [strip] using hr.le
    have hcast : ContinuousAt (fun y : ℝ => (y : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt
    exact (hf.1 _ hx).continuousAt.comp hcast
  exact hc.intervalIntegrable _ _

private lemma next_backward_mean {r : ℝ} {X : Fn}
    (hr : 0 < r) (hx : StripFunction r X) (α : ℝ) :
    Phase.phaseMean (backward X α) = 0 := by
  have hdiff : DifferentiableOn ℂ X
      {w : ℂ | w.im ∈ uIcc 0 (-(α : ℂ)).im} := by
    intro z hz
    have him : z.im = 0 := by
      simpa [Set.uIcc] using hz
    have hz' : z ∈ strip r := by
      simpa [strip, him] using hr.le
    exact (hx.1 z hz').differentiableAt.differentiableWithinAt
  exact Phase.mean_nabla (α : ℂ) X (next_traceInt hr hx)
    (next_traceInt hr (next_strip_back hx α)) hx.2.1 hdiff

private lemma next_meanZero_of_phaseMean {f : Fn}
    (h : Phase.phaseMean f = 0) : MeanZero f := by
  have hp : 0 < period := by
    unfold period
    positivity
  have hp' : (period : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne'
  unfold Phase.phaseMean at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hp')

theorem next_residue {r d α : ℝ} {E X Y : Fn} (hr : 0 < r) (hd : 0 < d)
    (he : StripFunction r E) (hm : MeanZero E)
    (hx : StripFunction r X)
    (hid : ∀ z ∈ strip r, E z = backward X α z + Y z) :
    ∃ R : Fn, StripFunction r R ∧ MeanZero R ∧ EqOn R Y (strip r) ∧
      ∀ z ∈ strip r, E z = backward X α z + R z := by
  have hb : StripFunction r (backward X α) :=
    next_strip_sub hx (next_strip_back hx α)
  refine ⟨E - backward X α, next_strip_sub he hb, ?_, ?_, ?_⟩
  · apply next_meanZero_of_phaseMean
    rw [Phase.mean_sub (next_traceInt hr he) (next_traceInt hr hb),
      next_backward_mean hr hx α, sub_zero]
    unfold Phase.phaseMean
    unfold MeanZero at hm
    rw [hm, mul_zero]
  · intro z hz
    change E z - backward X α z = Y z
    rw [hid z hz]
    ring
  · intro z _
    change E z = backward X α z + (E z - backward X α z)
    ring

end TwistBand
