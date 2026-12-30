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

private lemma half_forward_mem {z : ComplexPlane} (hz : z ∈ box α r d 1) :
    (z.1 + z.2 / 2, z.2) ∈ box α r d (1/2) := by
  refine ⟨?_, hz.2⟩
  change |(z.1 + z.2 / 2).im| + 1/2 * |z.2.im| ≤ r
  have him : (z.2 / 2).im = z.2.im / 2 := by
    have hs := congrArg Complex.im (show z.2 / 2 + z.2 / 2 = z.2 by ring)
    rw [Complex.add_im] at hs
    linarith
  rw [Complex.add_im, him]
  have ha := abs_add_le z.1.im (z.2.im / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  have hr : |z.1.im| + 1 * |z.2.im| ≤ r := hz.1
  linarith only [ha, hr]

private lemma half_forward_analytic (z : ComplexPlane) :
    AnalyticAt ℂ (fun p : ComplexPlane => (p.1 + p.2 / 2, p.2)) z := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  let T : ComplexPlane →L[ℂ] ComplexPlane := (f + (2 : ℂ)⁻¹ • g).prod g
  have he : (fun p : ComplexPlane => (p.1 + p.2 / 2, p.2)) =
      (T : ComplexPlane → ComplexPlane) := by
    funext p
    change (p.1 + p.2 / 2, p.2) = (p.1 + (2 : ℂ)⁻¹ * p.2, p.2)
    rw [div_eq_mul_inv, mul_comm p.2]
  rw [he]
  apply ContinuousLinearMap.analyticAt

theorem shift_half (h : Regular α r d (1/2) W) :
    Regular α r d 1 (forward W) ∧
    (∀ t : ℂ, Function.Periodic (sectionAt W t) (period:ℂ) →
      Function.Periodic (sectionAt (forward W) t) (period:ℂ)) ∧
    (∀ y t : ℂ, backward (sectionAt (forward W) t) t y = diff W y t) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    let f : ComplexPlane → ComplexPlane := fun p => (p.1 + p.2 / 2, p.2)
    have hf : AnalyticAt ℂ f z := half_forward_analytic z
    have hg : AnalyticAt ℂ (Function.uncurry W) (f z) :=
      h.an (f z) (half_forward_mem hz)
    exact hg.comp hf
  · intro z hz
    change W (z.1 + (period : ℂ) + z.2 / 2) z.2 = W (z.1 + z.2 / 2) z.2
    rw [add_right_comm]
    exact h.per (z.1 + z.2 / 2, z.2) (half_forward_mem hz)
  · intro z hz
    change W (conj z.1 + conj z.2 / 2) (conj z.2) =
      conj (W (z.1 + z.2 / 2) z.2)
    simpa only [map_add, map_div₀, map_ofNat] using
      h.real (z.1 + z.2 / 2, z.2) (half_forward_mem hz)
  · intro t hp y
    change W (y + (period : ℂ) + t / 2) t = W (y + t / 2) t
    rw [add_right_comm]
    exact hp (y + t / 2)
  · intro y t
    change W (y + t / 2) t - W (y - t + t / 2) t =
      W (y + t / 2) t - W (y - t / 2) t
    rw [show y - t + t / 2 = y - t / 2 by ring]

end Tilt

end TwistBand
