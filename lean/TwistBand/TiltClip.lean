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
theorem clip_field (h : Regular α r d ν W) (hr : r' < r) :
    Regular α r' d ν (clip r ν W) ∧
    (∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d → Function.Periodic (sectionAt (clip r ν W) t) (period:ℂ)) ∧
    (∀ z ∈ box α r d ν, clip r ν W z.1 z.2 = W z.1 z.2) := by
  have heq : ∀ y t : ℂ, |y.im| + ν * |t.im| ≤ r →
      clip r ν W y t = W y t := by
    intro y t hy
    simp only [clip, if_pos hy]
  have hper : ∀ t : ℂ, ‖t-(α:ℂ)‖ ≤ d →
      Function.Periodic (sectionAt (clip r ν W) t) (period:ℂ) := by
    intro t ht y
    change clip r ν W (y + (period : ℂ)) t = clip r ν W y t
    have hs : (y + (period : ℂ)).im = y.im := by simp
    by_cases hy : |y.im| + ν * |t.im| ≤ r
    · simp only [clip, hs, if_pos hy]
      exact h.per (y, t) ⟨hy, ht⟩
    · simp only [clip, hs, if_neg hy]
  refine ⟨⟨?_, ?_, ?_⟩, hper, fun z hz => heq z.1 z.2 hz.1⟩
  · intro z hz
    have hlt : |z.1.im| + ν * |z.2.im| < r :=
      lt_of_le_of_lt hz.1 hr
    have hc : Continuous (fun p : ComplexPlane => |p.1.im| + ν * |p.2.im|) :=
      (Complex.continuous_im.comp continuous_fst).abs.add
        (continuous_const.mul (Complex.continuous_im.comp continuous_snd).abs)
    have ho : IsOpen {p : ComplexPlane | |p.1.im| + ν * |p.2.im| < r} :=
      isOpen_lt hc continuous_const
    have hn : ∀ᶠ p : ComplexPlane in 𝓝 z, |p.1.im| + ν * |p.2.im| < r :=
      ho.mem_nhds hlt
    apply (h.an z ⟨hlt.le, hz.2⟩).congr
    filter_upwards [hn] with p hp
    simp only [Function.uncurry, clip, if_pos hp.le]
  · intro z hz
    exact hper z.2 hz.2 z.1
  · intro z hz
    have hy : |z.1.im| + ν * |z.2.im| ≤ r :=
      le_trans hz.1 hr.le
    have hc : |(conj z.1).im| + ν * |(conj z.2).im| ≤ r := by
      simpa only [Complex.conj_im, abs_neg] using hy
    rw [heq _ _ hc, heq _ _ hy]
    exact h.real z ⟨hy, hz.2⟩

end Tilt

end TwistBand
