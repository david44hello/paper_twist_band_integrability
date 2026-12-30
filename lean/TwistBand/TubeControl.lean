-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.GraphSucc

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

private lemma tube_compact {K Ω : Set ComplexPlane} {G : ComplexPlane → ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ Ω)
    (ho : IsOpen Ω) (hG : edgeReg Ω G) (ε : ℝ) (hp : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, ∀ z : ComplexPlane, dist z p ≤ r →
      z ∈ Ω ∧ ‖G z - G p‖ ≤ ε := by
  classical
  have hlocal : ∀ p : K, ∃ d : ℝ, 0 < d ∧
      ∀ z : ComplexPlane, dist z p.val < d →
        z ∈ Ω ∧ dist (G z) (G p.val) < ε / 2 := by
    intro p
    have hm : p.val ∈ Ω := hsub p.property
    have hc : ContinuousAt G p.val := (hG.1 p.val hm).continuousAt
    have hn : Ω ∩ (G ⁻¹' Metric.ball (G p.val) (ε / 2)) ∈ 𝓝 p.val :=
      inter_mem (ho.mem_nhds hm)
        (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hp)))
    obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨d, hd, ?_⟩
    intro z hz
    exact hb (Metric.mem_ball.mpr hz)
  choose δ hδ hsmall using hlocal
  have hcover : K ⊆ ⋃ p : K, Metric.ball p.val (δ p / 2) := by
    intro x hx
    exact mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hδ ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => Metric.ball p.val (δ p / 2))
    (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx₀)
  obtain ⟨his, _⟩ := mem_iUnion.mp hi
  obtain ⟨j, _, hmin⟩ :=
    s.exists_min_image (fun p => δ p / 2) ⟨i, his⟩
  refine ⟨δ j / 2, half_pos (hδ j), ?_⟩
  intro p hpk z hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hs hpk)
  obtain ⟨hks, hball⟩ := mem_iUnion.mp hk
  have hnear : dist p k.val < δ k / 2 := Metric.mem_ball.mp hball
  have hle : δ j / 2 ≤ δ k / 2 := hmin k hks
  have hzk : dist z k.val < δ k := by
    linarith only [dist_triangle z p k.val, hz, hle, hnear]
  have hpk' : dist p k.val < δ k := by
    linarith only [hnear, hδ k]
  obtain ⟨hzΩ, hzG⟩ := hsmall k z hzk
  have hpG := (hsmall k p hpk').2
  refine ⟨hzΩ, ?_⟩
  rw [← dist_eq_norm]
  calc
    dist (G z) (G p) ≤ dist (G z) (G k.val) + dist (G k.val) (G p) :=
      dist_triangle _ _ _
    _ ≤ ε := by
      rw [dist_comm (G k.val) (G p)]
      linarith only [hzG, hpG]

private lemma tube_periodic_extension (P : ℝ → Prop)
    (hP : Function.Periodic P period)
    (hbase : ∀ x ∈ Icc (0 : ℝ) period, P x) (x : ℝ) : P x := by
  let n : ℤ := ⌊x / period⌋
  have hlow : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ period_pos).mp (Int.floor_le (x / period))
  have hupp : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one (x / period))
  have hy : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    exact ⟨sub_nonneg.mpr hlow, by linarith only [hupp]⟩
  have heq : P (x - n • period + n • period) = P (x - n • period) :=
    (hP.zsmul n) (x - n • period)
  rw [sub_add_cancel] at heq
  exact heq.mpr (hbase _ hy)

theorem complex_tube {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L G : ComplexPlane → ℂ} {γ : ℝ → ℝ} (h : Generating F U Ω L)
    (he : GeneratesGraph F γ Ω L) (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hG : edgeReg Ω G) (ε : ℝ) (hp : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, ∀ z : ComplexPlane, dist z (edgeEmbed (x,successor F γ x)) ≤ r →
      z ∈ Ω ∧ ‖G z - G (edgeEmbed (x,successor F γ x))‖ ≤ ε := by
  let c : ℝ → ComplexPlane := fun x => edgeEmbed (x, successor F γ x)
  have hc : Continuous c := by
    change Continuous (fun x : ℝ => ((x : ℂ), (successor F γ x : ℂ)))
    fun_prop
  have hcΩ (x : ℝ) : c x ∈ Ω := (he x).1
  have hK : IsCompact (c '' Icc (0 : ℝ) period) :=
    isCompact_Icc.image hc
  have hne : (c '' Icc (0 : ℝ) period).Nonempty :=
    ⟨c 0, 0, ⟨le_rfl, period_pos.le⟩, rfl⟩
  have hsub : c '' Icc (0 : ℝ) period ⊆ Ω := by
    rintro _ ⟨x, _, rfl⟩
    exact hcΩ x
  obtain ⟨r, hr, hbound⟩ := tube_compact hK hne hsub h.op hG ε hp
  let a : ComplexPlane := ((period : ℂ), (period : ℂ))
  have hshift (x : ℝ) : c (x + period) = c x + a := by
    change (Complex.ofReal (x + period),
        Complex.ofReal (successor F γ (x + period))) =
      ((x : ℂ) + (period : ℂ), (successor F γ x : ℂ) + (period : ℂ))
    rw [hl x]
    simp only [Complex.ofReal_add]
  have hΩ (p : ComplexPlane) : p + a ∈ Ω ↔ p ∈ Ω := by
    constructor
    · intro hm
      have hm' : (p + a) - a ∈ Ω := (h.periodic (p + a) hm).2.1
      simpa only [add_sub_cancel_right] using hm'
    · intro hm
      exact (h.periodic p hm).1
  have hval (p : ComplexPlane) (hm : p ∈ Ω) : G (p + a) = G p :=
    hG.2 p hm
  refine ⟨r, hr, ?_⟩
  intro x z hz
  let v : ComplexPlane := z - c x
  have hv : ‖v‖ ≤ r := by
    change ‖z - c x‖ ≤ r
    rw [← dist_eq_norm]
    exact hz
  let P : ℝ → Prop := fun y =>
    v + c y ∈ Ω ∧ ‖G (v + c y) - G (c y)‖ ≤ ε
  have hper : Function.Periodic P period := by
    intro y
    apply propext
    unfold P
    rw [hshift y, ← add_assoc v (c y) a, hΩ (v + c y),
      hval (c y) (hcΩ y)]
    apply and_congr_right
    intro hm
    rw [hval (v + c y) hm]
  have hbase : ∀ y ∈ Icc (0 : ℝ) period, P y := by
    intro y hy
    apply hbound (c y) (mem_image_of_mem c hy) (v + c y)
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hv
  have hx := tube_periodic_extension P hper hbase x
  unfold P at hx
  have hvx : v + c x = z := sub_add_cancel z (c x)
  rw [hvx] at hx
  exact hx

end TwistBand
