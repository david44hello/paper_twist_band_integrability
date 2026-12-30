-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField
public import TwistBand.EulerStrip
public import TwistBand.EulerMean
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma fm_pair {f g : Fn} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (f w, g w)) z := by
  first
  | exact hf.prodMk hg
  | exact hf.prod hg

private lemma fm_comp {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {g : E → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun w => g (f w)) z := by
  first
  | exact hg.comp hf
  | exact hg.comp z hf

private lemma fm_inside {r : ℝ} {z : ℂ} (hz : |z.im| < r) :
    ∀ᶠ w in 𝓝 z, |w.im| < r := by
  have ho : IsOpen {w : ℂ | |w.im| < r} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  exact ho.mem_nhds hz

private lemma fm_deriv_period {W : Fn} {r : ℝ}
    (ha : AnalyticOnNhd ℂ W (strip r))
    (hp : ∀ z ∈ strip r, W (z + period) = W z + period)
    {z : ℂ} (hz : |z.im| < r) :
    deriv W (z + period) = deriv W z := by
  have hzp : z + (period : ℂ) ∈ strip r := by
    simpa [strip] using hz.le
  have h₁ := Phase.hasDerivAt_shift (period : ℂ) W z
    (ha _ hzp).differentiableAt
  have h₂ : HasDerivAt (fun w => W w + (period : ℂ)) (deriv W z) z :=
    (ha z hz.le).differentiableAt.hasDerivAt.add_const _
  have he : (fun w => W w + (period : ℂ)) =ᶠ[𝓝 z]
      Phase.shift (period : ℂ) W := by
    filter_upwards [fm_inside hz] with w hw
    exact (hp w hw.le).symm
  exact (h₁.congr_of_eventuallyEq he).unique h₂

private lemma fm_trace {f : Fn}
    (hf : ∀ x : ℝ, ContinuousAt f (x : ℂ)) :
    Phase.TraceInt f := by
  have hc : Continuous (fun x : ℝ => f (x : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hreal : ContinuousAt (fun y : ℝ => (y : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt
    have hcomp := Filter.Tendsto.comp (hf x) hreal
    exact hcomp
  unfold Phase.TraceInt
  exact hc.intervalIntegrable 0 period

private lemma fm_flux_mean {A : Fn} {t : ℂ} {d : ℝ}
    (hd : 0 < d) (ht : |t.im| ≤ d)
    (ha : AnalyticOnNhd ℂ A (strip (2*d)))
    (hp : ∀ z ∈ strip (2*d), A (z + period) = A z) :
    MeanZero (Phase.nabla t A) ∧ Phase.TraceInt (Phase.nabla t A) := by
  let B := localize (2*d) A
  have hper : Function.Periodic B (period : ℂ) := by
    intro z
    by_cases hz : |z.im| ≤ 2*d
    · simpa [B, localize, hz] using hp z hz
    · simp [B, localize, hz]
  have hb : ∀ z ∈ strip d, DifferentiableAt ℂ B z := by
    intro z hz
    change |z.im| ≤ d at hz
    have hz' : |z.im| < 2*d := by linarith
    have he : B =ᶠ[𝓝 z] A := by
      filter_upwards [fm_inside hz'] with w hw
      exact localize_eq A (show w ∈ strip (2*d) from hw.le)
    exact ((ha z hz'.le).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      he).differentiableAt
  have hhol : DifferentiableOn ℂ B
      {w : ℂ | w.im ∈ uIcc 0 (-t).im} := by
    intro w hw
    change w.im ∈ uIcc 0 (-t).im at hw
    rw [Complex.neg_im, mem_uIcc] at hw
    have ht' := abs_le.mp ht
    have hw' : w ∈ strip d := by
      change |w.im| ≤ d
      rw [abs_le]
      rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        constructor <;> linarith [ht'.1, ht'.2]
    exact (hb w hw').differentiableWithinAt
  have hi : Phase.TraceInt B := by
    apply fm_trace
    intro x
    have hx : (x : ℂ) ∈ strip d := by
      simpa [strip] using hd.le
    exact (hb _ hx).continuousAt
  have him : Phase.TraceInt (Phase.back t B) := by
    apply fm_trace
    intro x
    have hx : (x : ℂ) - t ∈ strip d := by
      simpa [strip] using ht
    have hc : ContinuousAt (fun w : ℂ => w - t) (x : ℂ) :=
      continuousAt_id.sub continuousAt_const
    have hcomp := Filter.Tendsto.comp (hb _ hx).continuousAt hc
    exact hcomp
  have hm := Phase.mean_nabla t B hi him hper hhol
  have hpos : 0 < period := by
    unfold period
    positivity
  have hne : (period : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  unfold Phase.phaseMean at hm
  have hzero : MeanZero (Phase.nabla t B) :=
    (mul_eq_zero.mp hm).resolve_left (inv_ne_zero hne)
  have he : (fun x : ℝ => Phase.nabla t A (x : ℂ)) =
      (fun x : ℝ => Phase.nabla t B (x : ℂ)) := by
    funext x
    have hx : (x : ℂ) - t ∈ strip (2*d) := by
      simpa [strip] using (show |t.im| ≤ 2*d by linarith)
    unfold Phase.nabla B
    rw [localize_real (by linarith : 0 ≤ 2*d) A x, localize_eq A hx]
  constructor
  · unfold MeanZero
    rw [he]
    exact hzero
  · unfold Phase.TraceInt
    rw [he]
    exact Phase.traceInt_nabla t B hi him

private lemma fm_real_deriv {G : Fn} {a : ℂ} {x : ℝ}
    (h : HasDerivAt G a (x : ℂ)) :
    HasDerivAt (fun y : ℝ => G (y : ℂ)) a x := by
  first
  | exact h.comp_ofReal
  | simpa using (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      (Complex.ofRealCLM.hasDerivAt (x := x))

private lemma fm_action_mean {G E N : Fn}
    (ha : ∀ x : ℝ, AnalyticAt ℂ G (x : ℂ))
    (hd : ∀ x : ℝ, HasDerivAt G (E x + N x) (x : ℂ))
    (hc : G (period : ℂ) = G ((0 : ℝ) : ℂ))
    (hn : MeanZero N ∧ Phase.TraceInt N) :
    MeanZero E := by
  have hi : Phase.TraceInt (deriv G) :=
    fm_trace (f := deriv G) (fun x => (ha x).deriv.continuousAt)
  have hf : ∀ x ∈ uIcc (0 : ℝ) period,
      HasDerivAt (fun y : ℝ => G (y : ℂ)) (deriv G (x : ℂ)) x := by
    intro x _
    exact fm_real_deriv (ha x).differentiableAt.hasDerivAt
  obtain ⟨hnzero, hnint⟩ := hn
  unfold Phase.TraceInt at hi hnint
  have hint : (∫ x in (0 : ℝ)..period, deriv G (x : ℂ)) =
      G (period : ℂ) - G ((0 : ℝ) : ℂ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi
  have he : (fun x : ℝ => E (x : ℂ)) =
      (fun x : ℝ => deriv G (x : ℂ) - N (x : ℂ)) := by
    funext x
    rw [(hd x).deriv, add_sub_cancel_right]
  unfold MeanZero at hnzero ⊢
  rw [he, intervalIntegral.integral_sub hi hnint, hint, hc, hnzero,
    sub_self, sub_zero]

theorem euler_zero {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
    {Ω : Set ComplexPlane} {α r d : ℝ} {V : Trial}
    (gen : Generating F U Ω L) (h : Shape α r d V)
    (hd : 0 < d) (ha : 4*d < r) (fit : fits Ω α r d V)
    {t : ℂ} (ht : ‖t - (α:ℂ)‖ ≤ d) :
    MeanZero (euler L (sectionAt V t) t) := by
  let W := sectionAt V t
  let G := Phase.actionPath L t W
  let A := Phase.outgoing L t W
  have htim : |t.im| ≤ d := by
    simpa using (Complex.abs_im_le_norm (t - (α : ℂ))).trans ht
  have hW : AnalyticOnNhd ℂ W (strip r) := by
    intro z hz
    have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => t) z := analyticAt_const
    have hcomp := fm_comp (E := ComplexPlane)
      (f := fun w : ℂ => (w,t)) (g := Function.uncurry V)
      (fm_pair hi hc) (h.analytic (z,t) ⟨hz, ht⟩)
    exact hcomp
  have hdeg : ∀ z ∈ strip r, W (z + period) = W z + period := by
    intro z hz
    exact h.degree (z,t) ⟨hz, ht⟩
  have hsub : ∀ z ∈ strip (2*d), z ∈ strip r := by
    intro z hz
    change |z.im| ≤ 2*d at hz
    change |z.im| ≤ r
    linarith
  have hshift : ∀ z ∈ strip (2*d), |(z+t).im| < r := by
    intro z hz
    change |z.im| ≤ 2*d at hz
    rw [Complex.add_im]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have hfit : ∀ z ∈ strip (2*d), (W z, W (z+t)) ∈ Ω := by
    intro z hz
    exact fit (z,t) ⟨hsub z hz, ht⟩
  have hreg : edgeReg Ω (edgeD₂ L) :=
    edge_reg_second (G := L) gen
      ⟨gen.holomorphic, fun p hp => (gen.periodic p hp).2.2⟩
  have han : ∀ z ∈ strip (2*d),
      AnalyticAt ℂ G z ∧ AnalyticAt ℂ A z := by
    intro z hz
    have hw := hW z (hsub z hz)
    have hw' := hW (z+t) (hshift z hz).le
    have hi : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : ℂ => t) z := analyticAt_const
    have htr : AnalyticAt ℂ (fun w : ℂ => w + t) z := hi.add hc
    have hp := fm_pair hw (fm_comp htr hw')
    have hpath := fm_comp hp (gen.holomorphic _ (hfit z hz))
    have hpart := fm_comp hp (hreg.1 _ (hfit z hz))
    exact ⟨hpath, (fm_comp htr hw'.deriv).mul hpart⟩
  have hper : ∀ z ∈ strip (2*d),
      G (z + period) = G z ∧ A (z + period) = A z := by
    intro z hz
    have hs := hshift z hz
    have hdp := fm_deriv_period hW hdeg hs
    have hv := hdeg z (hsub z hz)
    have hv' := hdeg (z+t) hs.le
    have hpart :
        Phase.partial₂ L (W z + period) (W (z+t) + period) =
          Phase.partial₂ L (W z) (W (z+t)) :=
      hreg.2 _ (hfit z hz)
    dsimp only [G, A, Phase.actionPath, Phase.outgoing]
    rw [add_right_comm z (period : ℂ) t, hv, hv', hdp, hpart]
    exact ⟨(gen.periodic _ (hfit z hz)).2.2, rfl⟩
  have haxis : ∀ x : ℝ, (x : ℂ) ∈ strip (2*d) := by
    intro x
    simpa [strip] using (show 0 ≤ 2*d by linarith)
  have hflux : MeanZero (Phase.nabla t A) ∧
      Phase.TraceInt (Phase.nabla t A) :=
    fm_flux_mean hd htim (fun z hz => (han z hz).2)
      (fun z hz => (hper z hz).2)
  refine fm_action_mean (G := G) (N := Phase.nabla t A)
    (fun x => (han _ (haxis x)).1) ?_ ?_ hflux
  · intro x
    have hx := haxis x
    exact Phase.actionPath_hasDerivAt L t W (x : ℂ)
      (gen.holomorphic _ (hfit _ hx)).differentiableAt
      (hW _ (hsub _ hx)).differentiableAt
      (hW _ (hshift _ hx).le).differentiableAt
  · simpa only [Complex.ofReal_zero, zero_add] using
      (hper ((0 : ℝ) : ℂ) (haxis 0)).1

end Joint

end TwistBand
