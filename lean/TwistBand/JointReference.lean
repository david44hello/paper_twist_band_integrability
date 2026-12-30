-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Joint
public import TwistBand.FixedDomain

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma reference_reduce (y : ℝ) :
    ∃ n : ℤ, y + (n : ℝ) * period ∈ Icc (0 : ℝ) period := by
  refine ⟨-⌊y / period⌋, ?_⟩
  rw [Int.cast_neg]
  have h₁ := (le_div_iff₀ period_pos).mp (Int.floor_le (y / period))
  have h₂ := (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one (y / period))
  constructor <;> linarith

private lemma reference_shift {f : ℝ → ℝ}
    (hp : Function.Periodic f period) (n : ℤ) (x : ℝ) :
    f (x + (n : ℝ) * period) = f x := by
  simpa only [zsmul_eq_mul] using (hp.zsmul n) x

private lemma reference_displacement {u : ℝ → ℝ}
    (hu : PositiveSpeed u) (hl : Lift u) :
    ∃ D : ℝ, ∀ y : ℝ, |u y - y| + 2 ≤ D := by
  let f : ℝ → ℝ := fun y => u y - y
  have hf : Continuous f := hu.1.continuous.sub continuous_id
  have hp : Function.Periodic f period := by
    intro y
    dsimp [f]
    rw [hl y]
    ring
  have hI : IsCompact (Icc (0 : ℝ) period) := isCompact_Icc
  obtain ⟨D, hD⟩ := (hI.image hf.abs).bddAbove
  refine ⟨D + 2, ?_⟩
  intro y
  obtain ⟨n, hn⟩ := reference_reduce y
  have hb : |f (y + (n : ℝ) * period)| ≤ D :=
    hD ⟨y + (n : ℝ) * period, hn, rfl⟩
  rw [reference_shift hp n y] at hb
  exact add_le_add hb le_rfl

private lemma reference_continuity {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f period)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℝ, |x - y| ≤ d → |f x - f y| ≤ ε := by
  have hI : IsCompact (Icc (-1 : ℝ) (period + 1)) := isCompact_Icc
  have huc : UniformContinuousOn f (Icc (-1 : ℝ) (period + 1)) :=
    hI.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ), ?_⟩
  intro x y hxy
  obtain ⟨n, hn⟩ := reference_reduce y
  have h₁ : |x - y| ≤ 1 := hxy.trans (min_le_left _ _)
  have h₂ : |x - y| ≤ δ / 2 := hxy.trans (min_le_right _ _)
  have hx : x + (n : ℝ) * period ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith [hn.1, hn.2, (abs_le.mp h₁).1, (abs_le.mp h₁).2]
  have hy : y + (n : ℝ) * period ∈ Icc (-1 : ℝ) (period + 1) := by
    constructor <;> linarith [hn.1, hn.2]
  have hd : dist (x + (n : ℝ) * period) (y + (n : ℝ) * period) < δ := by
    rw [Real.dist_eq, add_sub_add_right_eq_sub]
    exact lt_of_le_of_lt h₂ (half_lt_self hδ)
  have he : dist (f (x + (n : ℝ) * period)) (f (y + (n : ℝ) * period)) < ε := by
    apply hclose <;> assumption
  rw [Real.dist_eq, reference_shift hp n x, reference_shift hp n y] at he
  exact he.le

private lemma reference_re {z : ℂ} {a r : ℝ}
    (h : ‖z - (a : ℂ)‖ ≤ r) : |z.re - a| ≤ r := by
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    (Complex.abs_re_le_norm (z - (a : ℂ))).trans h

private lemma reference_edges {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {c ε η : ℝ}
    (h : Generating F U Ω L) (he : GeneratesGraph F (γ c) Ω L)
    (hc : Continuous (successor F (γ c))) (hl : Lift (successor F (γ c)))
    (hg : InvariantGraph F (γ c))
    (hε : 0 < ε) (hk : ∀ x p : ℝ, |p - γ c x| ≤ ε → inBand γ K x p)
    (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, ∀ x X : ℂ,
      ‖x - (a : ℂ)‖ ≤ d → ‖X - (successor F (γ c) a : ℂ)‖ ≤ d →
      Metric.ball (x,X) d ⊆ Ω ∧
      ‖L₁₂ L x X - L₁₂ L a (successor F (γ c) a)‖ ≤ η ∧
      inBand γ K x.re (L₁ L x X).re := by
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have hL₁ : edgeReg Ω (edgeD₁ L) := edge_reg_first h hL
  have hL₁₂ : edgeReg Ω (edgeD₂ (edgeD₁ L)) := edge_reg_second h hL₁
  obtain ⟨r, hr, hfirst⟩ := complex_tube h he hc hl hL₁ (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hmixed⟩ := complex_tube h he hc hl hL₁₂ η hη
  obtain ⟨t, ht, hcont⟩ := reference_continuity hg.1 hg.2.1 (half_pos hε)
  let d := min (r / 2) (min s t)
  have hd : 0 < d := lt_min (half_pos hr) (lt_min hs ht)
  have hdr : d ≤ r / 2 := min_le_left _ _
  have hdr' : d ≤ r := by linarith only [hdr, hr]
  have hds : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hdt : d ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, hd, ?_⟩
  intro a x X hx hX
  let p := edgeEmbed (a, successor F (γ c) a)
  have hdist : dist (x,X) p ≤ d := by
    change max (dist x (a : ℂ)) (dist X (successor F (γ c) a : ℂ)) ≤ d
    simpa only [dist_eq_norm] using (max_le hx hX)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    refine (hfirst a z ?_).1
    change dist z p ≤ r
    calc
      dist z p ≤ dist z (x,X) + dist (x,X) p := dist_triangle _ _ _
      _ ≤ d + d := add_le_add (Metric.mem_ball.mp hz).le hdist
      _ ≤ r := by linarith only [hdr]
  · have hm := (hmixed a (x,X) (hdist.trans hds)).2
    change ‖L₁₂ L x X - L₁₂ L a (successor F (γ c) a)‖ ≤ η at hm
    exact hm
  · have hf := (hfirst a (x,X) (hdist.trans hdr')).2
    change ‖L₁ L x X - L₁ L a (successor F (γ c) a)‖ ≤ ε / 2 at hf
    rw [(he a).2] at hf
    have hγ := hcont x.re a ((reference_re hx).trans hdt)
    rw [abs_sub_comm] at hγ
    apply hk
    calc
      |(L₁ L x X).re - γ c x.re| ≤
          |(L₁ L x X).re - γ c a| + |γ c a - γ c x.re| :=
        abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (reference_re hf) hγ
      _ = ε := by ring

theorem reference_tube {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ : ℝ → ℝ → ℝ} {K : Set ℝ} {c α ε : ℝ} {u : ℝ → ℝ}
    (h : Generating F U Ω L) (he : GeneratesGraph F (γ c) Ω L)
    (hc : Continuous (successor F (γ c))) (hl : Lift (successor F (γ c)))
    (hg : InvariantGraph F (γ c)) (hu : PositiveSpeed u) (hv : BaseConjugacy (successor F (γ c)) α u)
    (hε : 0 < ε) (hk : ∀ x p : ℝ, |p - γ c x| ≤ ε → inBand γ K x p) :
    ∃ M ρ : ℝ, Reference L Ω γ K u α M ρ := by
  obtain ⟨ha, hp, hpos, hreal, C, hC, hbound⟩ :=
    coeff_trace_laws h he hv hu
  obtain ⟨m, B, hm, hmB, hvI, haI, hB⟩ :=
    domain_reference (v := deriv u)
      (A := fun y => Row.r₁₂ L (u y, u (y + α))) (α := α)
      hu.2 hC hbound ha hp hpos
  have hBpos : 0 < B := hm.trans_le hmB
  have hprod : 0 < 3 * (B + 1) ^ 2 := by positivity
  let η := min 1 ((m / 2) / (3 * (B + 1) ^ 2))
  have hη : 0 < η := lt_min zero_lt_one (div_pos (half_pos hm) hprod)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηprod : η * (3 * (B + 1) ^ 2) ≤ m / 2 :=
    (le_div_iff₀ hprod).mp (min_le_right _ _)
  obtain ⟨d, hd, hedge⟩ := reference_edges h he hc hl hg hε hk hη
  obtain ⟨D, hD⟩ := reference_displacement hu hv.1
  have hBD : B ≤ max B D := le_max_left _ _
  obtain ⟨M, hM, hMd, hBM, hgood⟩ :=
    domain_constants hm (hmB.trans hBD) hd
  have hM' : max B D ≤ M := by linarith only [hBM]
  have hgoodB (a : ℝ) (ha' : a ∈ Icc m B) :
      ∀ z : ℂ, ‖z - (a : ℂ)‖ ≤ m / 2 → GoodValue M⁻¹ M z :=
    hgood a ⟨ha'.1, ha'.2.trans hBD⟩
  let ρ := min d (min (m / 2) η)
  have hρ : 0 < ρ := lt_min hd (lt_min (half_pos hm) hη)
  have hρd : ρ ≤ d := min_le_left _ _
  have hρm : ρ ≤ m / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M, ρ, hM, hρ, ?_, ?_, ?_⟩
  · intro y
    exact (hD y).trans ((le_max_right B D).trans hM')
  · intro y v hclose
    exact hgoodB (deriv u y) (hvI y) v (hclose.trans hρm)
  · intro y x X hx hX
    have hed := hedge (u y)
    rw [hv.2.2.2 y] at hed
    obtain ⟨hball, ht, hband⟩ := hed x X (hx.trans hρd) (hX.trans hρd)
    rw [hreal y] at ht
    refine ⟨?_, ?_, hband, ?_⟩
    · intro z hz
      exact hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le hMd))
    · have hnorm := domain_norm_bound ht (hB y).2 hη1
      exact hnorm.trans ((add_le_add hBD le_rfl).trans hBM)
    · intro v w hvc hwc
      refine hgoodB _ (haI y) (v * w * L₁₂ L x X) ?_
      have hmul := domain_product hη1 (hB y).1 (hB (y + α)).1 (hB y).2
        (hvc.trans hρη) (hwc.trans hρη) ht
      simpa only [Complex.ofReal_mul] using hmul.trans hηprod

end Joint

end TwistBand
