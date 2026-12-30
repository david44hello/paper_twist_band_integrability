-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Origin
public import TwistBand.FixedWidth

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}

private lemma start_strip_mono {r s : ℝ} (hrs : r ≤ s) :
    strip r ⊆ strip s := by
  intro z hz
  change |z.im| ≤ r at hz
  change |z.im| ≤ s
  exact hz.trans hrs

private lemma start_strip_add {r d s : ℝ} {x z : ℂ}
    (hx : x ∈ strip r) (hz : |z.im| ≤ d) (hrs : r + d ≤ s) :
    x + z ∈ strip s := by
  change |x.im| ≤ r at hx
  change |(x + z).im| ≤ s
  rw [Complex.add_im]
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  apply abs_le.mpr
  constructor
  · linarith only [hx₁, hz₁, hrs]
  · exact (add_le_add hx₂ hz₂).trans hrs

private lemma start_scale_bound (h : Prepared L Ω V A R Z α M B S e) :
    S^2 * e ≤ B * S^2 * e ∧ B * S^2 * e ≤ S / 64 := by
  constructor
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.hb (sq_nonneg S)) h.he.le
  · have hsq : S^2 ≤ S := by
      rw [sq]
      exact mul_le_of_le_one_right h.hs.le h.hs1
    calc
      B * S^2 * e = S^2 * (B * e) := by ring
      _ ≤ S^2 * (1 / 64) :=
        mul_le_mul_of_nonneg_left h.fit (sq_nonneg S)
      _ ≤ S / 64 := by linarith only [hsq]

set_option maxHeartbeats 600000 in
theorem phase_moves (h : Prepared L Ω V A R Z α M B S e) (ht : ‖t - (α:ℂ)‖ ≤ S^2*e/16) :
    Moves (step L V A R Z α t) S e B := by
  let p := step L V A R Z α t
  change Moves p S e B
  have hshift : ‖p.t - p.b‖ ≤ S^2 * e / 16 := ht
  obtain ⟨hscale, hsize⟩ := start_scale_bound h
  have hB : 0 ≤ B := le_trans zero_le_one h.hb
  have hnonneg : 0 ≤ B * S^2 * e :=
    (mul_nonneg (sq_nonneg S) h.he.le).trans hscale
  have hsmall : ‖p.t - p.b‖ ≤ S / 1024 := by
    linarith only [hshift, hscale, hsize]
  have hbim : p.b.im = 0 := by rfl
  have him : |p.t.im| ≤ S / 1024 := by
    have hi := (Complex.abs_im_le_norm (p.t - p.b)).trans hsmall
    rw [Complex.sub_im, hbim, sub_zero] at hi
    exact hi
  have himneg : |(-p.t).im| ≤ S / 1024 := by
    simpa only [Complex.neg_im, abs_neg] using him
  have hhalf : strip (S / 2) ⊆ strip 1 :=
    start_strip_mono (by linarith only [h.hs1])
  have hquarter : strip (S / 4) ⊆ strip (S / 2) :=
    start_strip_mono (by linarith only [h.hs])
  have hplus : ∀ y ∈ strip (S / 2), y + p.t ∈ strip 1 := by
    intro y hy
    exact start_strip_add hy him (by linarith only [h.hs1])
  have hminus : ∀ y ∈ strip (S / 4), y - p.t ∈ strip (S / 2) := by
    intro y hy
    rw [sub_eq_add_neg]
    exact start_strip_add hy himneg (by linarith only [h.hs])
  have hdZ : Differentiable ℂ Z := by
    intro z
    exact (h.an z (Set.mem_univ z)).differentiableAt
  have hwder (z : ℂ) :
      HasDerivAt p.w ((p.t - p.b) * deriv Z z) z := by
    exact (hdZ z).hasDerivAt.const_mul (p.t - p.b)
  have hdw (z : ℂ) : DifferentiableAt ℂ p.w z :=
    (hwder z).differentiableAt
  have hgd (z : ℂ) : deriv p.g z = 1 + deriv p.w z :=
    (p.g_hasDerivAt z (hdw z)).deriv
  have hmul : ‖p.t - p.b‖ * B ≤ B * S^2 * e / 16 := by
    calc
      ‖p.t - p.b‖ * B ≤ S^2 * e / 16 * B :=
        mul_le_mul_of_nonneg_right hshift hB
      _ = B * S^2 * e / 16 := by ring
  have hprod (u : ℂ) (hu : ‖u‖ ≤ B) :
      ‖(p.t - p.b) * u‖ ≤ B * S^2 * e / 16 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans hmul
  have hw : ∀ z ∈ strip 1,
      ‖p.w z‖ ≤ B * S^2 * e / 16 ∧
      ‖deriv p.w z‖ ≤ B * S^2 * e / 16 := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := h.bounded z hz
    constructor
    · exact hprod (Z z) hz₁
    · rw [(hwder z).deriv]
      exact hprod (deriv Z z) hz₂
  have hg : ∀ y ∈ strip (S / 2), p.g y ∈ strip (3 * S / 4) := by
    intro y hy
    have hwim : |(p.w y).im| ≤ B * S^2 * e / 16 :=
      (Complex.abs_im_le_norm (p.w y)).trans (hw y (hhalf hy)).1
    exact start_strip_add hy hwim (by linarith only [hsize, h.hs])
  refine ⟨hshift, fun y hy => hw y (hhalf hy), ?_, hg, ?_, ?_, ?_⟩
  · intro y hy
    have hy₁ := hhalf hy
    have hyp := hplus y hy
    constructor
    · have hfac : ‖(1 : ℂ) + Phase.delta p.t Z y‖ ≤ 16 * B := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, Phase.delta]
        linarith only [norm_sub_le (Z (y + p.t)) (Z y),
          (h.bounded (y + p.t) hyp).1, (h.bounded y hy₁).1, h.hb]
      rw [p.D_start Z (fun _ => rfl) y, norm_mul]
      calc
        _ ≤ ‖p.t - p.b‖ * (16 * B) :=
          mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
        _ = 16 * (‖p.t - p.b‖ * B) := by ring
        _ ≤ B * S^2 * e := by linarith only [hmul]
    · have hd := p.deriv_D (y + p.t) (hdw _) (hdw _)
      have hcancel : y + p.t - p.t = y := by ring
      simp only [Phase.back, hcancel] at hd
      have hD' : deriv p.D y = deriv p.w (y + p.t) - deriv p.w y := by
        rw [← hd, hgd (y + p.t), hgd y]
        ring
      rw [hD']
      refine (norm_sub_le _ _).trans ?_
      linarith only [(hw (y + p.t) hyp).2, (hw y hy₁).2, hnonneg]
  · intro y hy
    have hyw := (hw y (hhalf hy)).2
    rw [hgd y]
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith only [hyw, hsize, h.hs1]
    · rw [show (1 : ℂ) + deriv p.w y - 1 = deriv p.w y by ring]
      linarith only [hyw, hnonneg]
  · intro y hy
    have hym := hminus y hy
    have hyw := (hw y (hhalf (hquarter hy))).1
    have hymw := (hw (y - p.t) (hhalf hym)).1
    refine ⟨hym, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : p.g (y - p.t) - (y - p.b) =
          p.w (y - p.t) - (p.t - p.b) := by
        unfold Phase.Step.g
        ring
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      linarith only [hymw, hsmall, hsize, h.hs]
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : p.g y - p.b - (y - p.b) = p.w y := by
        unfold Phase.Step.g
        ring
      rw [heq]
      linarith only [hyw, hsize, h.hs]
  · intro y hy
    have hgy : p.g y ∈ strip S :=
      start_strip_mono (show 3 * S / 4 ≤ S by linarith only [h.hs])
        (hg y (hquarter hy))
    refine ⟨hdw y, hdw (y - p.t), ?_, ?_⟩
    · exact (h.lift.lift.an (p.g y) hgy).differentiableAt
    · exact h.lift.eqn (p.g y) hgy

end Origin

end TwistBand
