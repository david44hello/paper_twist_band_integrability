-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltBalance
public import TwistBand.TakeControl

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}

private lemma balanced_ne_zero {w : ℂ} (hM : 1 ≤ M)
    (hw : GoodValue M⁻¹ M w) : w ≠ 0 := by
  have hp : 0 < M⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM)
  intro he
  subst w
  cases hw <;> simp only [one_div, inv_zero, Complex.zero_re, norm_zero] at * <;>
    linarith

private lemma balanced_ratio_analytic {f : ℂ → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z.2) :
    AnalyticAt ℂ (fun p : ComplexPlane => f p.2) z := by
  have hs : AnalyticAt ℂ (Prod.snd : ComplexPlane → ℂ) z := by
    apply (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
  first
  | exact hf.comp hs
  | exact hf.comp z hs

theorem balanced_regular (hr : 0 < r') (ha : Regular α r d (1/2) A)
    (hh : Regular α r d (1/2) H) (hM : 1 ≤ M)
    (hg : ∀ z ∈ box α r d (1/2), GoodValue M⁻¹ M (A z.1 z.2))
    (h1 : AnalyticOnNhd ℂ (originRatio r' A H) (Metric.closedBall (α:ℂ) d))
    (h2 : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → originRatio r' A H (conj t) = conj (originRatio r' A H t)) :
    Regular α r d (1/2) (balanced r' A H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have ht : z.2 ∈ Metric.closedBall (α : ℂ) d := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hz.2
    have hratio := balanced_ratio_analytic (z := z) (h1 z.2 ht)
    have hne : Function.uncurry A z ≠ 0 :=
      balanced_ne_zero hM (hg z hz)
    have hnum := (hh.an z hz).add hratio
    change AnalyticAt ℂ (fun p : ComplexPlane =>
      (Function.uncurry H p + originRatio r' A H p.2) / Function.uncurry A p) z
    first
    | exact hnum.div (ha.an z hz) hne
    | simp only [div_eq_mul_inv]
      exact hnum.mul ((ha.an z hz).inv hne)
  · intro z hz
    unfold balanced
    rw [hh.per z hz, ha.per z hz]
  · intro z hz
    unfold balanced
    rw [hh.real z hz, ha.real z hz, h2 z.2 hz.2, map_div₀, map_add]

end Tilt

end TwistBand
