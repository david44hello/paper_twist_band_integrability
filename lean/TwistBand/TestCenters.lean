-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestSample
public import TwistBand.TestTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Division Spectral Joint Disk

variable {α d D r τ x b g η w : ℝ} {K Q q : ℕ} {i n : ℤ}
  {A R c G X Y E : Trial} {f : Fn} {H : Modes} {I : ℤ → ℂ}

theorem get_sample (hs : Scale α Q) (hd : d ≤ Disk.width Q)
    (h : Samples A R c α d r τ x b g K Q)
    (hn : n ∈ support (K*Q)) (hi : |center n i-α| ≤ d) :
    ∃ (q : ℕ) (j : ℤ), 0 < q ∧ q ≤ 2*K*Q ∧ center n i = center q j ∧
      ∃ G X Y E f, Sample A R c G X Y E f (center q j) r τ x b g := by
  obtain ⟨hne,hu⟩ := (retained_mode hn).1
  obtain ⟨q,j,hq,hq',cop,he⟩ := reduced_center (i:=i) hne
  rw [he] at hi
  have hp := pole_large hs hd (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) hi
  rw [Int.natAbs_natCast] at hp
  exact ⟨q,j,hq,hq'.trans hu,he,h q j hq (hq'.trans hu) hp cop hi⟩

theorem center_wave (hn : n ≠ 0) (i : ℤ) : wave n (center n i) = 1 := by
  have h := (delta_zero_iff hn (center n i)).mpr ⟨i,rfl⟩
  exact sub_eq_zero.mp h

private theorem trace_cont {a : ℝ} {Z : Trial} {t : ℂ}
    (hr : 0 < r) (h : Joint.Field a r D Z) (ht : ‖t-(a:ℂ)‖ ≤ D) :
    Continuous (fun x : ℝ => Z x t) := by
  have h0 : |(0:ℝ)| ≤ r := by simpa using hr.le
  have heq : row (sectionAt Z t) 0 = fun x : ℝ => Z x t := by
    funext x
    simp [row,sectionAt]
  rw [← heq]
  exact continuous_row_parseval (slice_analytic h ht) h0

/-- At a retained singularity the original residue is just the negative
quadratic remainder, since the backward difference is zero in that mode. -/
theorem first_poles (hs : Scale α Q) (hd : d ≤ Disk.width Q)
    (h : Samples A R c α d r τ x b g K Q)
    (hr : 0 < r) (hτ : 0 ≤ τ) (hD : d ≤ D) (hR : Joint.Field α r D R) :
    resonantBound (reflection R) α d r (K*Q) b := by
  intro n hn i hi v hv
  obtain ⟨q,j,_,_,he,G,X,Y,E,f,z⟩ := get_sample hs hd h hn hi
  have hne := (retained_mode hn).1.1
  have hneg : wave ((-n : ℤ):ℝ) (center n i) = 1 := by
    have hval : wave ((-n : ℤ):ℝ) (center n i) = (wave n (center n i))⁻¹ := by
      simp [wave,Complex.exp_neg]
    rw [hval,center_wave hne,inv_one]
  rw [he] at hi hneg ⊢
  let a := center q j
  have ha : ‖(a:ℂ)-(α:ℂ)‖ ≤ D := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using hi.trans hD
  have hz : ‖(a:ℂ)-(a:ℂ)‖ ≤ τ := by simpa using hτ
  have hm := (root_criterion (-n) (a:ℂ)).mpr hneg
  have heq := fourier_relation (show |(a:ℂ).im| ≤ r by simpa using hr.le)
    (slice_analytic z.flux hz) (z.flux.per a hz)
    (slice_analytic z.quad hz) (z.quad.per a hz)
    (trace_cont hr hR ha) (trace_cont hr z.rest hz) z.eqn.self_of_nhds (-n)
  have hzero := (root_compatible z.zero z.vanishing (-n) (root_criterion _ _).mp).1
  have hstr : closedBox a r 0 ⊆ closedBox a r τ := fun _ hy => ⟨hy.1,hy.2.trans hτ⟩
  have hY : Joint.Field a r 0 Y := ⟨z.rest.analytic.mono hstr,
    fun t ht => z.rest.per t (ht.trans hτ),fun y hy => z.rest.real _ (hstr hy)⟩
  have htest := test_residue hr (show |-v| ≤ r by rwa [abs_neg])
    (slice_analytic hR ha) (hR.per _ ha) hY (z.sizeY _ hz) hzero heq hm
  unfold atHeight at htest ⊢
  rw [reflected_coefficient hr.le hR ha]
  simpa only [weightAt,Int.cast_neg,neg_neg, mul_neg,neg_mul] using htest

theorem flux_comparison (data : DivisionData (reflection R) H I α d η K Q)
    (hK : 1 ≤ K) (hw : 0 < w) (hr : 0 < r) (ht : η/(Q:ℝ)^2 < τ)
    (hd : d ≤ D) (hq : 0 < q) (hq' : q ≤ 2*K*Q) (hc : |center q i-α| < d)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hg : 0 ≤ g) (hR : Joint.Field α (r+w) D R)
    (hs : Sample A R c G X Y E f (center q i) (r+w) τ x b g)
    (hsub : resonantBound (reflection R) α d (r+w) (K*Q) b) :
    let t := (center q i:ℂ)
    rowBound 2 (sectionAt (reflection (out w (K*Q) H)) t - zeroMeanPart (sectionAt G t))
      r (fullCost K Q η w x b g) := by
  have h0 := data.margin
  have hq0 := data.scale.pos
  have hτ : 0 < τ := (show 0 < η/(Q:ℝ)^2 by positivity).trans ht
  have hz : ‖(center q i:ℂ)-(center q i:ℂ)‖ ≤ τ := by simpa using hτ.le
  exact compare_full hr hw h0 hx hb hg (slice_analytic hs.flux hz)
    (hs.flux.per _ hz) hs.sizeG
    (fun v hv => sample_columns data hK hw (by positivity : 0 < r+w) ht hd hq hq' hc hb hx hR hs hsub
      v (hv.trans (le_add_of_nonneg_right hw.le)))

end Testing

end TwistBand
