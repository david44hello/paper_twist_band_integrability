-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.TestSecond
public import TwistBand.TestDeltaSubtract
public import TwistBand.PhaseNormBridge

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

private lemma center_factor_norm (hδ : 0 < δ) (N : ℕ) (n : ℤ) :
    ‖factor δ N n‖ ≤ 1 := by
  have ht := Poisson.truncation hδ N n
  unfold factor
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2.1

private lemma center_low_bound {f : Fn} (hδ : 0 < δ)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (z : ℤ → ℂ)
    (hz : ∑ n ∈ Projected.support N, ‖z n‖^2 ≤ x^2)
    (he : ∑ n ∈ Projected.support N,
      ‖coefficient (row f 0) n * weightAt v n - z n‖^2 ≤ c^2) :
    ∑ n ∈ Projected.support N,
      ‖factor δ N n * coefficient (row f 0) n * weightAt v n‖^2 ≤
        (2*(x+c))^2 := by
  have h := Testing.column_bound (N := N) (v := v) hδ hx hc
    (fun n => coefficient (row f 0) n) z hz he
  rw [parseval_poly] at h
  exact h

private lemma center_project_eq {f : Fn}
    (hm : coefficient (row (Testing.zeroMeanPart f) 0) 0 = 0)
    (hcoeff : ∀ n : ℤ, n ≠ 0 →
      coefficient (row (Testing.zeroMeanPart f) 0) n = coefficient (row f 0) n) :
    Poisson.project δ N (Testing.zeroMeanPart f) =
      polynomial N (fun n => factor δ N n * coefficient (row f 0) n) := by
  calc
    _ = polynomial N (fun n =>
        factor δ N n * coefficient (row (Testing.zeroMeanPart f) 0) n) :=
      Testing.mean_removed hm
    _ = _ := by
      funext y
      unfold polynomial
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      exact congrArg (fun a : ℂ => factor δ N n * a * wave n y)
        (hcoeff n hn0)

private lemma center_polynomial_bound {a : ℤ → ℂ}
    (hr : 0 < r) (hb : 0 ≤ b)
    (h : ∀ v : ℝ, |v| ≤ r →
      ∑ n ∈ Projected.support N, ‖a n * weightAt v n‖^2 ≤ b^2) :
    rowBound 2 (polynomial N a) r b := by
  intro v hv
  rw [parseval_poly]
  exact h v hv

private lemma center_strip_data {f : Fn} (hr : 0 < r) (hb : 0 ≤ b)
    (ha : AnalyticOnNhd ℂ f (strip r)) (hp : Function.Periodic f (period:ℂ))
    (hsize : rowBound 2 f r b) :
    coefficient (row (Testing.zeroMeanPart f) 0) 0 = 0 ∧
    (∀ n : ℤ, n ≠ 0 →
      coefficient (row (Testing.zeroMeanPart f) 0) n = coefficient (row f 0) n) ∧
    rowBound 2 (Testing.zeroMeanPart f) r (2*b) := by
  obtain ⟨hmean, hs, hcoeff⟩ := Testing.strip_center hr ha hp hb hsize
  refine ⟨?_, ?_, hs⟩
  · change (∫ z in (0:ℝ)..period, Testing.zeroMeanPart f z) = 0 at hmean
    simpa [coefficient, row, wave] using
      congrArg (fun a : ℂ => a/(period:ℂ)) hmean
  · intro n hn
    simpa [row] using hcoeff n hn

private lemma center_reverse {f g : Fn} (h : rowBound 2 (g-f) r b) :
    rowBound 2 (f-g) r b := by
  rw [← neg_sub]
  intro v hv
  simpa only [rowPower, Pi.neg_apply, norm_neg] using h v hv

private lemma center_tail_bound {f : Fn} (hr : 0 < r) (hδ : 0 < δ)
    (hb : 0 ≤ b) (ha : AnalyticOnNhd ℂ f (strip (r+δ)))
    (hp : Function.Periodic f (period:ℂ)) (hs : rowBound 2 f (r+δ) b) :
    rowBound 2 (f - Poisson.project δ N f) r (3*Real.exp (-δ*N)*b) := by
  exact Poisson.tail (Or.inr rfl) hδ hb ha hp hs N

private lemma center_join {f g : Fn} (hr : 0 < r)
    (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hf : AnalyticOnNhd ℂ f (strip r))
    (hg : AnalyticOnNhd ℂ g (strip r))
    (hlo : rowBound 2 g r x) (hhi : rowBound 2 (f-g) r c) :
    rowBound 2 f r (2*(x+c)) := by
  have hs := Testing.row_sum hx hc hg.continuousOn
    (hf.continuousOn.sub hg.continuousOn) hlo hhi
  rw [show g + (f-g) = f by abel] at hs
  exact hs

theorem center_sum {f : Fn} (hr : 0 < r) (hδ : 0 < δ) (hb : 0 ≤ b)
    (ha : AnalyticOnNhd ℂ f (strip (r+δ))) (hp : Function.Periodic f (period:ℂ))
    (hsize : rowBound 2 f (r+δ) b) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : ∀ v : ℝ, |v| ≤ r → ∃ z : ℤ → ℂ,
      (∑ n ∈ Projected.support N, ‖z n‖^2 ≤ x^2) ∧
      ∑ n ∈ Projected.support N, ‖coefficient (row f 0) n * weightAt v n - z n‖^2 ≤ c^2) :
    rowBound 2 (Testing.zeroMeanPart f) r (2*(2*(x+c)+3*Real.exp (-δ*N)*(2*b))) := by
  let g := Testing.zeroMeanPart f
  let p := Poisson.project δ N g
  obtain ⟨hm, hcoeff, hcenter⟩ :=
    center_strip_data (add_pos hr hδ) hb ha hp hsize
  have han : AnalyticOnNhd ℂ g (strip (r+δ)) := by
    intro y hy
    exact (ha y hy).sub analyticAt_const
  have hper : Function.Periodic g (period:ℂ) := by
    intro y
    unfold g Testing.zeroMeanPart
    rw [hp y]
  have heq : p = polynomial N
      (fun n => factor δ N n * coefficient (row f 0) n) :=
    center_project_eq (δ := δ) (N := N) hm hcoeff
  have hlo : rowBound 2 p r (2*(x+c)) := by
    rw [heq]
    intro v hv
    obtain ⟨z, hz, he⟩ := h v hv
    exact Testing.column_bound (N := N) (v := v) hδ hx hc
      (fun n => coefficient (row f 0) n) z hz he
  have htail : rowBound 2 (g-p) r (3*Real.exp (-δ*N)*(2*b)) :=
    center_tail_bound (N := N) hr hδ (by positivity) han hper hcenter
  have hcont : ContinuousOn p (strip r) :=
    (Poisson.projected_laws _ _ _).1.continuousOn.mono (subset_univ _)
  have hgcont : ContinuousOn g (strip r) :=
    han.continuousOn.mono (fun _ hz =>
      le_trans hz (le_add_of_nonneg_right hδ.le))
  have hs := Testing.row_sum (by positivity : 0 ≤ 2*(x+c))
    (by positivity : 0 ≤ 3*Real.exp (-δ*N)*(2*b))
    hcont (hgcont.sub hcont) hlo htail
  rw [show p + (g-p) = g by abel] at hs
  exact hs

end Tilt

end TwistBand
