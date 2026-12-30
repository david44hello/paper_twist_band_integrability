-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Tilt
public import TwistBand.PatchAlgebra
public import TwistBand.PatchGood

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

private lemma flip_integral {f g : ℝ → ℂ} {a b : ℝ}
    (h : ∀ x, f x = -g x) :
    (∫ x in a..b, f x) = -(∫ x in a..b, g x) := by
  have he : f = fun x => -g x := funext h
  rw [he, intervalIntegral.integral_neg]

private lemma flip_mul_left {z w u : ℂ} (h : z = -w) :
    z * u = -(w * u) := by
  rw [h, neg_mul]

private lemma flip_mul_right {z w u : ℂ} (h : z = -w) :
    u * z = -(u * w) := by
  rw [h, mul_neg]

private lemma flip_div {z w u : ℂ} (h : z = -w) :
    z / u = -(w / u) := by
  rw [h, neg_div]

private lemma flip_smul {z w : ℂ} {u : ℝ} (h : z = -w) :
    u • z = -(u • w) := by
  rw [h, smul_neg]

private lemma flip_zero {z w : ℂ} (hw : w = 0) (h : z = -w) :
    z = 0 := by
  rw [h, hw, neg_zero]

private lemma flip_norm_bound {z w : ℂ} {m : ℝ} (hw : ‖w‖ ≤ m)
    (h : z = -w) : ‖z‖ ≤ m := by
  rw [h, norm_neg]
  exact hw

theorem negate (h : Regular α r d ν W)
    (hm : vanishes W α d) (hb : bounded α r d ν W M)
    (hp : resonantBound W α d' r' N η) :
    Regular α r d ν (-W) ∧ vanishes (-W) α d ∧ bounded α r d ν (-W) M ∧
    resonantBound (-W) α d' r' N η := by
  have hreg : Regular α r d ν (-W) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (h.an z hz).neg
    · intro z hz
      change -(W (z.1 + period) z.2) = -(W z.1 z.2)
      rw [h.per z hz]
    · intro z hz
      change -(W (conj z.1) (conj z.2)) = conj (-(W z.1 z.2))
      rw [h.real z hz, map_neg]
  have hbound : bounded α r d ν (-W) M := by
    intro z hz
    change ‖-(W z.1 z.2)‖ ≤ M
    rw [norm_neg]
    exact hb z hz
  refine ⟨hreg, ?hmean, hbound, ?hres⟩
  case' hmean =>
    intro s hs
    refine flip_zero (hm s hs) ?_
  case' hres =>
    intro k hk j hj y hy
    refine flip_norm_bound (hp k hk j hj y hy) ?_
  all_goals
    repeat
      first
      | rfl
      | apply flip_div
      | apply flip_mul_left
      | apply flip_mul_right
      | apply flip_smul
      | apply flip_integral
        intro u

end Tilt

end TwistBand
