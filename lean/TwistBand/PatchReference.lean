-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Patch

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division Spectral
open scoped ComplexConjugate
variable {α r d a s e M k u b v β τ τ' r' : ℝ} {V A R H w W : Trial}
    {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {t : ℂ}
variable {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {ρ δ : ℝ}

private lemma patch_close_real {p : ℂ} {x y : ℝ}
    (hd : δ ≤ ρ/2) (hp : ‖p - (x : ℂ)‖ ≤ δ)
    (hxy : |x-y| ≤ ρ/2) :
    ‖p - (y : ℂ)‖ ≤ ρ := by
  have hxy' : ‖(x : ℂ) - (y : ℂ)‖ ≤ ρ/2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hxy
  calc
    ‖p - (y : ℂ)‖ =
        ‖(p - (x : ℂ)) + ((x : ℂ) - (y : ℂ))‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ ‖p - (x : ℂ)‖ + ‖(x : ℂ) - (y : ℂ)‖ := norm_add_le _ _
    _ ≤ δ + ρ/2 := add_le_add hp hxy'
    _ ≤ ρ := by linarith

private lemma patch_shift_real {x y t : ℂ}
    (hx : ‖x - (y+t)‖ ≤ 2*a)
    (ht : ‖t - (α : ℂ)‖ ≤ d)
    (hs : 2*a + d ≤ δ) :
    |x.re - (y.re + α)| ≤ δ := by
  have hdist : ‖x - (y + (α : ℂ))‖ ≤ δ := by
    calc
      ‖x - (y + (α : ℂ))‖ =
          ‖(x - (y+t)) + (t - (α : ℂ))‖ := by
            congr 1
            ring
      _ ≤ ‖x - (y+t)‖ + ‖t - (α : ℂ)‖ := norm_add_le _ _
      _ ≤ 2*a + d := add_le_add hx ht
      _ ≤ δ := hs
  simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] using
    (Complex.abs_re_le_norm (x - (y + (α : ℂ)))).trans hdist

theorem patch_of_close {f : ℝ → ℝ} (ref : Reference L Ω γ K f α M ρ)
    (hd : δ ≤ ρ/2)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |f x-f y| ≤ ρ/2 ∧ |deriv f x-deriv f y| ≤ ρ/2)
    (hs : 2*a + d ≤ δ) (hv : Shape α r d V) (hc : close f α r d δ V) :
    Patch L Ω γ K V α r d a M := by
  have hdρ : δ ≤ ρ := by linarith [ref.slack]
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one ref.size
  refine ⟨ref.size, hv, ?_, ?_⟩
  · intro z hz
    exact ref.speed z.1.re (slope V z.1 z.2) ((hc z hz).2.trans hdρ)
  · intro z hz x hx hnear
    have ht : ‖z.2 - (α : ℂ)‖ ≤ d := hz.2
    have hxbox : (x,z.2) ∈ closedBox α r d := ⟨hx, ht⟩
    have hre : |x.re - (z.1.re + α)| ≤ δ :=
      patch_shift_real hnear ht hs
    obtain ⟨hf, hf'⟩ := hshift x.re (z.1.re + α) hre
    obtain ⟨hzv, hzs⟩ := hc z hz
    obtain ⟨hxv, hxs⟩ := hc (x,z.2) hxbox
    have hp : ‖V z.1 z.2 - f z.1.re‖ ≤ ρ :=
      hzv.trans hdρ
    have hq : ‖V x z.2 - f (z.1.re + α)‖ ≤ ρ :=
      patch_close_real hd hxv hf
    have hp' : ‖slope V z.1 z.2 - deriv f z.1.re‖ ≤ ρ :=
      hzs.trans hdρ
    have hq' : ‖slope V x z.2 - deriv f (z.1.re + α)‖ ≤ ρ :=
      patch_close_real hd hxs hf'
    obtain ⟨hball, hmixed, hband, hgood⟩ :=
      ref.edge z.1.re (V z.1 z.2) (V x z.2) hp hq
    have hmem : (V z.1 z.2, V x z.2) ∈ Ω :=
      hball (Metric.mem_ball_self (inv_pos.mpr hM))
    exact ⟨hmem, hmixed, hband,
      hgood (slope V z.1 z.2) (slope V x z.2) hp' hq'⟩

end Joint

end TwistBand
