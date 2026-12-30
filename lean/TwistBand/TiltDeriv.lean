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

private lemma difference_mem {z : ComplexPlane}
    (hz : z ∈ box α r d (ν+1/2)) :
    (z.1+z.2/2,z.2) ∈ box α r d ν ∧
    (z.1-z.2/2,z.2) ∈ box α r d ν := by
  have hy : |z.1.im| + (ν+1/2)*|z.2.im| ≤ r := hz.1
  have him : (z.2/2).im = z.2.im/2 := by
    have he : z.2/2 + z.2/2 = z.2 := by ring
    have hi := congrArg Complex.im he
    rw [Complex.add_im] at hi
    linarith
  have hab : |(z.2/2).im| = |z.2.im|/2 := by
    rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor
  · refine ⟨?_, hz.2⟩
    change |(z.1+z.2/2).im| + ν*|z.2.im| ≤ r
    rw [Complex.add_im]
    linarith only [hy, hab, abs_add_le z.1.im (z.2/2).im]
  · refine ⟨?_, hz.2⟩
    change |(z.1-z.2/2).im| + ν*|z.2.im| ≤ r
    rw [Complex.sub_im, sub_eq_add_neg]
    have ha := abs_add_le z.1.im (-(z.2/2).im)
    rw [abs_neg] at ha
    linarith only [hy, hab, ha]

private lemma difference_shift_an (z : ComplexPlane) :
    AnalyticAt ℂ (fun p : ComplexPlane => (p.1+p.2/2,p.2)) z ∧
    AnalyticAt ℂ (fun p : ComplexPlane => (p.1-p.2/2,p.2)) z := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  let u := (2 : ℂ)⁻¹ • g
  have half (w : ℂ) : w/2 = (2 : ℂ)⁻¹ * w := by
    rw [div_eq_mul_inv, mul_comm]
  simp only [half]
  constructor
  · change AnalyticAt ℂ ((f + u).prod g) z
    apply ContinuousLinearMap.analyticAt
  · change AnalyticAt ℂ ((f - u).prod g) z
    apply ContinuousLinearMap.analyticAt

private lemma difference_comp {f : ComplexPlane → ComplexPlane}
    {g : ComplexPlane → ℂ} {z : ComplexPlane}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (fun p => g (f p)) z := by
  exact hg.comp hf

theorem difference_regular (h : Regular α r d ν W) :
    Regular α r d (ν+1/2) (diff W) := by
  constructor
  · intro z hz
    obtain ⟨hp, hm⟩ := difference_mem hz
    obtain ⟨fp, fm⟩ := difference_shift_an z
    exact (difference_comp fp (h.an _ hp)).sub
      (difference_comp fm (h.an _ hm))
  · intro z hz
    obtain ⟨hp, hm⟩ := difference_mem hz
    unfold diff
    rw [show z.1 + period + z.2/2 = z.1 + z.2/2 + period by ring,
        show z.1 + period - z.2/2 = z.1 - z.2/2 + period by ring]
    exact congrArg₂ (fun a b : ℂ => a - b) (h.per _ hp) (h.per _ hm)
  · intro z hz
    obtain ⟨hp, hm⟩ := difference_mem hz
    have htwo : conj (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by ring, map_add, map_one]
    have hc : conj (z.2/2) = conj z.2/2 := by
      simp only [div_eq_mul_inv, map_mul, map_inv₀, htwo]
    simpa only [diff, map_add, map_sub, hc] using
      congrArg₂ (fun a b : ℂ => a - b) (h.real _ hp) (h.real _ hm)

end Tilt

end TwistBand
