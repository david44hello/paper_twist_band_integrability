-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Prepare
public import TwistBand.Extension
public import TwistBand.EulerMean
public import TwistBand.EulerStrip
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Fixed Cutoff Division

private lemma orbit_real_deriv {G : Fn} {d : ℂ} {x : ℝ}
    (hg : HasDerivAt G d (x : ℂ)) :
    HasDerivAt (fun y : ℝ => G y) d x := by
  have hi : HasFDerivAt (fun y : ℝ => (y : ℂ)) Complex.ofRealCLM x :=
    Complex.ofRealCLM.hasFDerivAt
  have hd := ((hg.hasFDerivAt.restrictScalars ℝ).comp x hi).hasDerivAt
  change HasDerivAt (fun y : ℝ => G y) (Complex.ofReal (1 : ℝ) • d) x at hd
  simpa only [Complex.ofReal_one, one_smul] using hd

private lemma orbit_axis_periodic {f : Fn}
    (hf : ∀ x : ℝ, f ((x : ℂ) + period) = f x) :
    Function.Periodic (fun z : ℂ => f (z.re : ℂ)) (period : ℂ) := by
  intro z
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_add] using hf z.re

private lemma orbit_axis_mean (E G R : Fn) (α : ℝ)
    (hg : ∀ x : ℝ, G ((x : ℂ) + period) = G x)
    (hr : ∀ x : ℝ, R ((x : ℂ) + period) = R x)
    (hd : ∀ x : ℝ, HasDerivAt G (E x + backward R α x) (x : ℂ))
    (hce : Continuous (fun x : ℝ => E x))
    (hcr : Continuous (fun x : ℝ => R x)) :
    MeanZero E := by
  refine zero_euler_mean_of_periodic_action E (fun z : ℂ => G (z.re : ℂ)) α
    (orbit_axis_periodic hg) (fun z : ℂ => R (z.re : ℂ))
    (orbit_axis_periodic hr) ?_ hce ?_
  · intro x
    simpa only [backward, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_sub]
      using orbit_real_deriv (hd x)
  · simpa only [Complex.ofReal_re] using hcr

private lemma orbit_deriv_period {V : Fn} {r : ℝ}
    (hc : LiftOn r V) (z : ℂ) (hz : z ∈ strip r) :
    deriv V (z + period) = deriv V z := by
  have hzp : z + period ∈ strip r := by
    simpa [strip] using hz
  have hd := Phase.hasDerivAt_shift (period : ℂ) V z
    (hc.an _ hzp).differentiableAt
  have heq : Phase.shift (period : ℂ) V = fun w => V w + period :=
    funext hc.period_eq
  rw [heq] at hd
  exact hd.unique ((hc.an _ hz).differentiableAt.hasDerivAt.add_const (period : ℂ))

private lemma orbit_axis_continuous {f : Fn}
    (hf : ∀ x : ℝ, ContinuousAt f (x : ℂ)) :
    Continuous (fun x : ℝ => f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (hf x).comp (x := x) Complex.continuous_ofReal.continuousAt

private lemma orbit_shift_continuous {f : Fn}
    (hf : Continuous (fun x : ℝ => f x)) (α : ℝ) :
    Continuous (fun x : ℝ => f ((x : ℂ) + α)) := by
  have hs : Continuous (fun x : ℝ => x + α) := by fun_prop
  simpa only [Function.comp_def, Complex.ofReal_add] using hf.comp hs

private lemma orbit_edge_continuous {Ω : Set ComplexPlane}
    {V : Fn} {α r : ℝ} {G : ComplexPlane → ℂ}
    (hG : edgeReg Ω G) (hfit : fits Ω V α r)
    (hx : ∀ x : ℝ, (x : ℂ) ∈ strip r)
    (hV : Continuous (fun x : ℝ => V x)) :
    Continuous (fun x : ℝ => G (V x, V ((x : ℂ) + α))) := by
  have hp : Continuous (fun x : ℝ => (V x, V ((x : ℂ) + α))) :=
    hV.prodMk (orbit_shift_continuous hV α)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (hG.1 _ (hfit _ (hx x))).continuousAt.comp (x := x) hp.continuousAt

theorem lift_euler_zero {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {V : Fn} {α r : ℝ} (h : Generating F U Ω L)
    (hr : 0 < r) (hc : LiftOn r V) (hfit : fits Ω V α r) :
    MeanZero (euler L V α) := by
  have hx (x : ℝ) : (x : ℂ) ∈ strip r := by
    simp [strip, hr.le]
  have hxa (x : ℝ) : (x : ℂ) + α ∈ strip r := by
    simp [strip, hr.le]
  have hreg : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h₁ : edgeReg Ω (edgeD₁ L) := edge_reg_first h hreg
  have h₂ : edgeReg Ω (edgeD₂ L) := edge_reg_second h hreg
  have hV : Continuous (fun x : ℝ => V x) :=
    orbit_axis_continuous fun x => (hc.an _ (hx x)).continuousAt
  have hdV : Continuous (fun x : ℝ => deriv V x) :=
    orbit_axis_continuous fun x => (hc.an _ (hx x)).deriv.continuousAt
  have hleft : Continuous (fun x : ℝ => L₁ L (V x) (V ((x : ℂ) + α))) :=
    orbit_edge_continuous h₁ hfit hx hV
  have hright : Continuous (fun x : ℝ => L₂ L (V x) (V ((x : ℂ) + α))) :=
    orbit_edge_continuous h₂ hfit hx hV
  have hprev : Continuous (fun x : ℝ => L₂ L (V ((x : ℂ) - α)) (V x)) := by
    have hs : Continuous (fun x : ℝ => x - α) := by fun_prop
    simpa only [Function.comp_def, Complex.ofReal_sub, sub_add_cancel]
      using hright.comp hs
  refine orbit_axis_mean (euler L V α) (Phase.actionPath L α V)
    (Phase.outgoing L α V) α ?_ ?_ ?_ ?_ ?_
  · intro x
    unfold Phase.actionPath
    rw [add_right_comm (x : ℂ) (period : ℂ) (α : ℂ),
      hc.period_eq, hc.period_eq]
    exact (h.periodic _ (hfit _ (hx x))).2.2
  · intro x
    unfold Phase.outgoing
    rw [add_right_comm (x : ℂ) (period : ℂ) (α : ℂ),
      orbit_deriv_period hc _ (hxa x), hc.period_eq, hc.period_eq]
    exact congrArg (fun c : ℂ => deriv V ((x : ℂ) + α) * c)
      (h₂.2 _ (hfit _ (hx x)))
  · intro x
    exact Phase.actionPath_hasDerivAt L α V x
      (h.holomorphic _ (hfit _ (hx x))).differentiableAt
      (hc.an _ (hx x)).differentiableAt
      (hc.an _ (hxa x)).differentiableAt
  · exact hdV.mul (hleft.add hprev)
  · exact (orbit_shift_continuous hdV α).mul hright

end TwistBand
