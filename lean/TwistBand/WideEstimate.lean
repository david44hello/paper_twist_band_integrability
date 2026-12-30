-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.GraphSucc

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

private lemma wide_periodic_bound {f : ℝ → ℝ}
    (hc : Continuous f) (hp : Function.Periodic f period) :
    ∃ B : ℝ, ∀ x : ℝ, f x ≤ B := by
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) period).Nonempty from ⟨0, le_rfl, period_pos.le⟩)
    hc.continuousOn
  refine ⟨f a, ?_⟩
  intro x
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) ≤ x / period := Int.floor_le _
  have hn' : x / period < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hy : x - (n : ℝ) * period ∈ Icc (0 : ℝ) period := by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ period_pos).mp hn)
    · have hlt := (div_lt_iff₀ period_pos).mp hn'
      linarith
  have heq := hp.zsmul n (x - (n : ℝ) * period)
  rw [zsmul_eq_mul, sub_add_cancel] at heq
  rw [heq]
  exact hmax hy

private lemma wide_edge_bound {F : Plane → Plane} {Ω : Set ComplexPlane}
    {L G : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}
    (he : GeneratesGraph F γ Ω L)
    (hu : Continuous u) (hu' : Lift u) (hv : BaseConjugacy (successor F γ) α u)
    (hG : edgeReg Ω G)
    (hclose : ∀ᶠ s in 𝓝[>] (0 : ℝ), fits Ω (V s) α (width s) ∧
      ∀ z ∈ strip (width s),
        ‖G (V s z, V s (z+α)) - G (edgeEmbed (u z.re, u (z.re+α)))‖ ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      fits Ω (V s) α (width s) ∧
      ∀ z ∈ strip (width s), ‖G (V s z, V s (z+α))‖ ≤ B := by
  let p : ℝ → ComplexPlane := fun x => edgeEmbed (u x, u (x + α))
  have hmem : ∀ x : ℝ, p x ∈ Ω := by
    intro x
    change ((u x : ℂ), (u (x + α) : ℂ)) ∈ Ω
    rw [← hv.2.2.2 x]
    exact (he (u x)).1
  have hp : Continuous p := by
    dsimp only [p, edgeEmbed]
    fun_prop
  have hc : Continuous (fun x => ‖G (p x)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hGx : ContinuousAt G (p x) := (hG.1 (p x) (hmem x)).continuousAt
    have hpx : ContinuousAt p x := hp.continuousAt
    exact (hGx.comp hpx).norm
  have hper : Function.Periodic (fun x => ‖G (p x)‖) period := by
    intro x
    have hx : p (x + period) =
        ((p x).1 + (period : ℂ), (p x).2 + (period : ℂ)) := by
      dsimp only [p, edgeEmbed]
      rw [add_right_comm x period α, hu' x, hu' (x + α),
        Complex.ofReal_add, Complex.ofReal_add]
    change ‖G (p (x + period))‖ = ‖G (p x)‖
    rw [hx, hG.2 (p x) (hmem x)]
  obtain ⟨C, hC⟩ := wide_periodic_bound hc hper
  have hC0 : 0 ≤ C := (norm_nonneg (G (p 0))).trans (hC 0)
  refine ⟨1 + C, by linarith, ?_⟩
  filter_upwards [hclose] with s hs
  refine ⟨hs.1, ?_⟩
  intro z hz
  have hd : ‖G (V s z, V s (z+α)) - G (p z.re)‖ ≤ 1 := hs.2 z hz
  calc
    ‖G (V s z, V s (z+α))‖ =
        ‖G (V s z, V s (z+α)) - G (p z.re) + G (p z.re)‖ := by
          rw [sub_add_cancel]
    _ ≤ ‖G (V s z, V s (z+α)) - G (p z.re)‖ + ‖G (p z.re)‖ :=
      norm_add_le _ _
    _ ≤ 1 + C := add_le_add hd (hC z.re)

theorem wide_estimate {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ}
    (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hf : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hu : Continuous u) (hu' : Lift u) (hv : BaseConjugacy (successor F γ) α u)
    (hclose : ∀ G, edgeReg Ω G → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s in 𝓝[>] (0:ℝ), fits Ω (V s) α (width s) ∧ ∀ z ∈ strip (width s),
      ‖G (V s z,V s (z+α)) - G (edgeEmbed (u z.re,u (z.re+α)))‖ ≤ ε)
    (hD : ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ z ∈ strip (width s), ‖deriv (V s) z‖ ≤ M / Real.sqrt s) :
    wide Ω L V α := by
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h₁ : edgeReg Ω (edgeD₁ L) := edge_reg_first h hL
  have h₂ : edgeReg Ω (edgeD₂ L) := edge_reg_second h hL
  obtain ⟨B₁, hB₁, H₁⟩ :=
    wide_edge_bound he hu hu' hv h₁ (hclose (edgeD₁ L) h₁ 1 one_pos)
  obtain ⟨B₂, hB₂, H₂⟩ :=
    wide_edge_bound he hu hu' hv h₂ (hclose (edgeD₂ L) h₂ 1 one_pos)
  obtain ⟨M, hM, hder⟩ := hD
  refine ⟨M * (B₁ + B₂), mul_pos hM (add_pos hB₁ hB₂), ?_⟩
  have hspos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hslt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos))
  filter_upwards [H₁, H₂, hder, hspos, hslt] with s hs₁ hs₂ hd hs hs'
  refine ⟨hs₁.1, ?_⟩
  intro z hz
  have hz' : z - (α : ℂ) ∈ strip (width s) := by
    simpa only [strip, mem_setOf_eq, Complex.sub_im, Complex.ofReal_im, sub_zero]
      using hz
  have hleft : ‖L₁ L (V s z) (V s (z+α))‖ ≤ B₁ :=
    hs₁.2 z hz
  have hright : ‖L₂ L (V s (z-α)) (V s z)‖ ≤ B₂ := by
    have hb := hs₂.2 (z - (α : ℂ)) hz'
    rw [sub_add_cancel] at hb
    exact hb
  have hsum :
      ‖L₁ L (V s z) (V s (z+α)) + L₂ L (V s (z-α)) (V s z)‖ ≤ B₁ + B₂ :=
    (norm_add_le _ _).trans (add_le_add hleft hright)
  have hroot : s ≤ Real.sqrt s := by
    nlinarith [Real.sq_sqrt hs.le, Real.sqrt_nonneg s]
  have hd' : ‖deriv (V s) z‖ ≤ M / s :=
    (hd z hz).trans (div_le_div_of_nonneg_left hM.le hs hroot)
  unfold euler
  rw [norm_mul]
  calc
    _ ≤ (M / s) * (B₁ + B₂) :=
      mul_le_mul hd' hsum (norm_nonneg _) (div_nonneg hM.le hs.le)
    _ = M * (B₁ + B₂) / s := by ring

end TwistBand
