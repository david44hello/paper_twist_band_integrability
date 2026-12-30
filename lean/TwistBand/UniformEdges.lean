-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Row

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row WeightedEuler

def edgeEmbed (p : Plane) : ComplexPlane :=
  ((p.1 : ℂ), (p.2 : ℂ))

def edgeReal (G : ComplexPlane → ℂ) (p : Plane) : ℝ :=
  (G (edgeEmbed p)).re

def edgeD₁ (G : ComplexPlane → ℂ) (p : ComplexPlane) : ℂ :=
  deriv (fun z => G (z, p.2)) p.1

def edgeD₂ (G : ComplexPlane → ℂ) (p : ComplexPlane) : ℂ :=
  deriv (fun z => G (p.1, z)) p.2

def edgeReg (Ω : Set ComplexPlane) (G : ComplexPlane → ℂ) : Prop :=
  AnalyticOnNhd ℂ G Ω ∧
  ∀ p ∈ Ω, G (p.1 + period, p.2 + period) = G p

private lemma edge_slice_first {G : ComplexPlane → ℂ} {p : ComplexPlane}
    (ha : AnalyticAt ℂ G p) :
    HasDerivAt (fun z => G (z, p.2))
      (fderiv ℂ G p ((1, 0) : ComplexPlane)) p.1 := by
  have ht : HasDerivAt (fun z : ℂ => (z, p.2))
      ((1, 0) : ComplexPlane) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 ht

private lemma edge_slice_second {G : ComplexPlane → ℂ} {p : ComplexPlane}
    (ha : AnalyticAt ℂ G p) :
    HasDerivAt (fun z => G (p.1, z))
      (fderiv ℂ G p ((0, 1) : ComplexPlane)) p.2 := by
  have ht : HasDerivAt (fun z : ℂ => (p.1, z))
      ((0, 1) : ComplexPlane) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 ht

private lemma edge_translate_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g k : 𝕜 → 𝕜} {a b : 𝕜}
    (hd : DifferentiableAt 𝕜 g (a + b))
    (he : ∀ᶠ z in 𝓝 a, k z = g (z + b)) :
    deriv g (a + b) = deriv k a := by
  have ht : HasDerivAt (fun z : 𝕜 => z + b) 1 a :=
    (hasDerivAt_id' a).add_const b
  have hh : HasDerivAt (fun z => g (z + b)) (deriv g (a + b)) a := by
    simpa only [Function.comp_def, mul_one, one_mul] using hd.hasDerivAt.comp a ht
  have hk : HasDerivAt k (deriv g (a + b)) a :=
    hh.congr_of_eventuallyEq he
  exact hk.deriv.symm

private lemma edge_eval_analytic {G : ComplexPlane → ℂ} {p : ComplexPlane}
    (ha : AnalyticAt ℂ G p) (v : ComplexPlane) :
    AnalyticAt ℂ (fun q => fderiv ℂ G q v) p := by
  let ev : (ComplexPlane →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ v
  change AnalyticAt ℂ (ev ∘ fderiv ℂ G) p
  apply AnalyticAt.comp
  · apply ContinuousLinearMap.analyticAt
  · exact ha.fderiv

lemma edge_reg_first {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L G : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (hG : edgeReg Ω G) :
    edgeReg Ω (edgeD₁ G) := by
  constructor
  · intro p hp
    have ha : AnalyticAt ℂ
        (fun q => fderiv ℂ G q ((1, 0) : ComplexPlane)) p :=
      edge_eval_analytic (hG.1 p hp) (1, 0)
    refine ha.congr ?_
    filter_upwards [h.op.mem_nhds hp] with q hq
    exact (edge_slice_first (hG.1 q hq)).deriv.symm
  · intro p hp
    let q : ComplexPlane := (p.1 + period, p.2 + period)
    have hq : q ∈ Ω := (h.periodic p hp).1
    refine edge_translate_deriv
      (a := p.1) (b := (period : ℂ))
      (g := fun z => G (z, q.2)) (k := fun z => G (z, p.2))
      (edge_slice_first (hG.1 q hq)).differentiableAt ?_
    have ht : ContinuousAt (fun z : ℂ => (z, p.2)) p.1 := by fun_prop
    have he : ∀ᶠ z in 𝓝 p.1, (z, p.2) ∈ Ω :=
      ht (h.op.mem_nhds hp)
    filter_upwards [he] with z hz
    exact (hG.2 (z, p.2) hz).symm

lemma edge_reg_second {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L G : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (hG : edgeReg Ω G) :
    edgeReg Ω (edgeD₂ G) := by
  constructor
  · intro p hp
    have ha : AnalyticAt ℂ
        (fun q => fderiv ℂ G q ((0, 1) : ComplexPlane)) p :=
      edge_eval_analytic (hG.1 p hp) (0, 1)
    refine ha.congr ?_
    filter_upwards [h.op.mem_nhds hp] with q hq
    exact (edge_slice_second (hG.1 q hq)).deriv.symm
  · intro p hp
    let q : ComplexPlane := (p.1 + period, p.2 + period)
    have hq : q ∈ Ω := (h.periodic p hp).1
    refine edge_translate_deriv
      (a := p.2) (b := (period : ℂ))
      (g := fun z => G (q.1, z)) (k := fun z => G (p.1, z))
      (edge_slice_second (hG.1 q hq)).differentiableAt ?_
    have ht : ContinuousAt (fun z : ℂ => (p.1, z)) p.2 := by fun_prop
    have he : ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ Ω :=
      ht (h.op.mem_nhds hp)
    filter_upwards [he] with z hz
    exact (hG.2 (p.1, z) hz).symm

private lemma edge_real_deriv {G : ComplexPlane → ℂ} {x y : ℝ}
    (ha : AnalyticAt ℂ G (edgeEmbed (x, y))) :
    HasDerivAt (fun t : ℝ => edgeReal G (x, t))
      (edgeReal (edgeD₂ G) (x, y)) y := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => G ((x : ℂ), z)) (y : ℂ) :=
    (edge_slice_second ha).differentiableAt
  exact hd.hasDerivAt.real_of_complex

private lemma edge_embed_continuous : Continuous edgeEmbed := by
  unfold edgeEmbed
  fun_prop

lemma edge_real_continuous {Ω : Set ComplexPlane}
    {G : ComplexPlane → ℂ} (hG : edgeReg Ω G) :
    ContinuousOn (edgeReal G) (edgeEmbed ⁻¹' Ω) := by
  intro p hp
  have ha : ContinuousAt G (edgeEmbed p) :=
    (hG.1 _ hp).continuousAt
  have hb : ContinuousAt (G ∘ edgeEmbed) p :=
    ha.comp edge_embed_continuous.continuousAt
  exact (Complex.continuous_re.continuousAt.comp hb).continuousWithinAt

lemma edge_real_periodic {Ω : Set ComplexPlane}
    {G : ComplexPlane → ℂ} (hG : edgeReg Ω G)
    (x y : ℝ) (hp : edgeEmbed (x, y) ∈ Ω) :
    edgeReal G (x + period, y + period) = edgeReal G (x, y) := by
  simp only [edgeReal, edgeEmbed, Complex.ofReal_add]
  exact congrArg Complex.re (hG.2 ((x : ℂ), (y : ℂ)) hp)

private lemma edge_domain_periodic {F : Plane → Plane} {U : Set Plane}
    {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
    (h : Generating F U Ω L) (x y : ℝ) :
    (x + period, y + period) ∈ edgeEmbed ⁻¹' Ω ↔
      (x, y) ∈ edgeEmbed ⁻¹' Ω := by
  simp only [mem_preimage, edgeEmbed, Complex.ofReal_add]
  constructor
  · intro hp
    have hm := (h.periodic _ hp).2.1
    change ((x : ℂ) + (period : ℂ) - (period : ℂ),
      (y : ℂ) + (period : ℂ) - (period : ℂ)) ∈ Ω at hm
    rw [show (x : ℂ) + (period : ℂ) - (period : ℂ) = (x : ℂ) by ring,
      show (y : ℂ) + (period : ℂ) - (period : ℂ) = (y : ℂ) by ring] at hm
    exact hm
  · intro hp
    exact (h.periodic _ hp).1

private def edgeBudget (A D E J : ComplexPlane → ℂ)
    (γ : ℝ → ℝ) (p : Plane) : ℝ :=
  max (max |edgeReal A p| |edgeReal D p + deriv γ p.2|)
    (max |edgeReal E p| |edgeReal J p|)

private lemma edge_continuous_max {s : Set Plane} {u v : Plane → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun p => max (u p) (v p)) s := by
  have he : (fun p => max (u p) (v p)) =
      (fun p => (u p + v p + |u p - v p|) * (2 : ℝ)⁻¹) := by
    funext p
    rcases le_total (u p) (v p) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [he]
  exact ((hu.add hv).add (hu.sub hv).abs).mul continuousOn_const

private lemma edge_budget_continuous {Ω : Set ComplexPlane}
    {A D E J : ComplexPlane → ℂ} {γ : ℝ → ℝ}
    (hA : edgeReg Ω A) (hD : edgeReg Ω D)
    (hE : edgeReg Ω E) (hJ : edgeReg Ω J)
    (hc : ContDiff ℝ 1 γ) :
    ContinuousOn (edgeBudget A D E J γ) (edgeEmbed ⁻¹' Ω) := by
  have hγ : ContinuousOn (fun p : Plane => deriv γ p.2) (edgeEmbed ⁻¹' Ω) :=
    ((hc.continuous_deriv le_rfl).comp continuous_snd).continuousOn
  have ha := edge_real_continuous hA
  have hd := edge_real_continuous hD
  have he := edge_real_continuous hE
  have hj := edge_real_continuous hJ
  exact edge_continuous_max
    (edge_continuous_max ha.abs (hd.add hγ).abs)
    (edge_continuous_max he.abs hj.abs)

private lemma edge_budget_periodic {Ω : Set ComplexPlane}
    {A D E J : ComplexPlane → ℂ} {γ : ℝ → ℝ}
    (hA : edgeReg Ω A) (hD : edgeReg Ω D)
    (hE : edgeReg Ω E) (hJ : edgeReg Ω J)
    (hc : ContDiff ℝ 1 γ) (hg : Function.Periodic γ period)
    (x y : ℝ) (hp : (x, y) ∈ edgeEmbed ⁻¹' Ω) :
    edgeBudget A D E J γ (x + period, y + period) =
      edgeBudget A D E J γ (x, y) := by
  have hγ : deriv γ (y + period) = deriv γ y := by
    refine edge_translate_deriv (g := γ) (k := γ) (a := y) (b := period)
      ((hc.differentiable (by simp)) _) ?_
    exact Eventually.of_forall fun t => (hg t).symm
  simp only [edgeBudget, edge_real_periodic hA x y hp,
    edge_real_periodic hD x y hp, edge_real_periodic hE x y hp,
    edge_real_periodic hJ x y hp, hγ]

private lemma edge_periodic_extension (P : ℝ → Prop)
    (hP : Function.Periodic P period)
    (hbase : ∀ x ∈ Icc (0 : ℝ) period, P x) (x : ℝ) : P x := by
  have hp : 0 < period := by
    unfold period
    positivity
  let n : ℤ := ⌊x / period⌋
  have hn : (n : ℝ) * period ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hn' : x < ((n : ℝ) + 1) * period :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hx : x - n • period ∈ Icc (0 : ℝ) period := by
    rw [zsmul_eq_mul]
    constructor <;> linarith
  have he := (hP.zsmul n) (x - n • period)
  rw [sub_add_cancel] at he
  rw [he]
  exact hbase _ hx

private lemma edge_compact_tube {s : Set Plane} {f : ℝ → ℝ}
    {b : Plane → ℝ}
    (hs : IsOpen s) (hf : Continuous f)
    (hgraph : ∀ x : ℝ, (x, f x) ∈ s)
    (hb : ContinuousOn b s) :
    ∃ C r : ℝ, 0 < r ∧ ∀ x ∈ Icc (0 : ℝ) period,
      ∀ d : ℝ, |d| ≤ r →
        (x, f x + d) ∈ s ∧ b (x, f x + d) ≤ C := by
  let shift : Plane → Plane := fun p => (p.1, f p.1 + p.2)
  have hshift : Continuous shift := by
    dsimp [shift]
    fun_prop
  have hopen : IsOpen (shift ⁻¹' s) := hs.preimage hshift
  have hsub : Icc (0 : ℝ) period ×ˢ ({0} : Set ℝ) ⊆ shift ⁻¹' s := by
    rintro ⟨x, d⟩ ⟨_, hd⟩
    change d = 0 at hd
    subst d
    change (x, f x + 0) ∈ s
    simpa using hgraph x
  obtain ⟨u, v, hu, hv, hxu, hzv, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  have hv₀ : (0 : ℝ) ∈ v := hzv (mem_singleton 0)
  obtain ⟨r, hr, hrv⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds hv₀)
  let K : Set Plane := Icc (0 : ℝ) period ×ˢ Metric.closedBall (0 : ℝ) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKs : MapsTo shift K s := by
    intro p hp
    exact huv ⟨hxu hp.1, hrv hp.2⟩
  have hcont : ContinuousOn (b ∘ shift) K :=
    hb.comp hshift.continuousOn hKs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  refine ⟨C, r, hr, ?_⟩
  intro x hx d hd
  have hxd : (x, d) ∈ K := by
    refine ⟨hx, ?_⟩
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hd
  exact ⟨hKs hxd, hC ⟨(x, d), hxd, rfl⟩⟩

private lemma edge_uniform_tube {s : Set Plane} {f : ℝ → ℝ}
    {b : Plane → ℝ}
    (hs : IsOpen s) (hf : Continuous f) (hl : Lift f)
    (hgraph : ∀ x : ℝ, (x, f x) ∈ s)
    (hb : ContinuousOn b s)
    (hsper : ∀ x y : ℝ, (x + period, y + period) ∈ s ↔ (x, y) ∈ s)
    (hbper : ∀ x y : ℝ, (x, y) ∈ s →
      b (x + period, y + period) = b (x, y)) :
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ x y : ℝ, |y - f x| ≤ r →
      (x, y) ∈ s ∧ b (x, y) ≤ B := by
  obtain ⟨C, r, hr, hbase⟩ := edge_compact_tube hs hf hgraph hb
  refine ⟨max 1 C, r, le_max_left _ _, hr, ?_⟩
  intro x y hy
  let d := y - f x
  have hd : |d| ≤ r := hy
  let P : ℝ → Prop := fun t =>
    (t, f t + d) ∈ s ∧ b (t, f t + d) ≤ C
  have hp : Function.Periodic P period := by
    intro t
    apply propext
    change ((t + period, f (t + period) + d) ∈ s ∧
      b (t + period, f (t + period) + d) ≤ C) ↔
      ((t, f t + d) ∈ s ∧ b (t, f t + d) ≤ C)
    rw [hl t, show f t + period + d = f t + d + period by ring]
    constructor
    · rintro ⟨hm, hh⟩
      have hm' := (hsper t (f t + d)).mp hm
      rw [hbper t (f t + d) hm'] at hh
      exact ⟨hm', hh⟩
    · rintro ⟨hm, hh⟩
      refine ⟨(hsper t (f t + d)).mpr hm, ?_⟩
      rw [hbper t (f t + d) hm]
      exact hh
  have hpx : P x :=
    edge_periodic_extension P hp (fun t ht => hbase t ht d hd) x
  change (x, f x + d) ∈ s ∧ b (x, f x + d) ≤ C at hpx
  have he : f x + d = y := by
    dsimp [d]
    ring
  rw [he] at hpx
  exact ⟨hpx.1, hpx.2.trans (le_max_right _ _)⟩

private lemma edge_segment_bound {a b r t : ℝ} (hb : |b - a| ≤ r)
    (ht : t ∈ uIcc a b) : |t - a| ≤ r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hb
  rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
  change min a b ≤ t ∧ t ≤ max a b at ht
  have hmin : a - r ≤ min a b := le_min (by linarith) (by linarith)
  have hmax : max a b ≤ a + r := max_le (by linarith) (by linarith)
  apply abs_le.mpr
  constructor <;> linarith [ht.1, ht.2]

private lemma edge_quadratic {Ω : Set ComplexPlane} {G : ComplexPlane → ℂ}
    {x a b r B : ℝ}
    (hG : AnalyticOnNhd ℂ G Ω)
    (hD : AnalyticOnNhd ℂ (edgeD₂ G) Ω)
    (hB : 0 ≤ B) (hb : |b - a| ≤ r)
    (hbound : ∀ t : ℝ, |t - a| ≤ r →
      edgeEmbed (x, t) ∈ Ω ∧ |edgeReal (edgeD₂ (edgeD₂ G)) (x, t)| ≤ B) :
    |taylorError (fun t => edgeReal G (x, t)) a b
      (edgeReal (edgeD₂ G) (x, a))| ≤ B * (b - a) ^ 2 := by
  have hd₁ : ∀ t : ℝ, |t - a| ≤ r →
      HasDerivAt (fun u : ℝ => edgeReal G (x, u))
        (edgeReal (edgeD₂ G) (x, t)) t := by
    intro t ht
    exact edge_real_deriv (x := x) (y := t) (hG _ (hbound t ht).1)
  have hd₂ : ∀ t : ℝ, |t - a| ≤ r →
      HasDerivAt (fun u : ℝ => edgeReal (edgeD₂ G) (x, u))
        (edgeReal (edgeD₂ (edgeD₂ G)) (x, t)) t := by
    intro t ht
    exact edge_real_deriv (x := x) (y := t) (hD _ (hbound t ht).1)
  refine taylorError_quadratic ?_ hB ?_
  · intro t ht
    exact (hd₁ t (edge_segment_bound hb ht)).differentiableAt
  · intro t ht
    have htr := edge_segment_bound hb ht
    rw [(hd₁ t htr).deriv]
    have haux :
        |taylorError (fun u => edgeReal (edgeD₂ G) (x, u)) a t 0| ≤
          B * |t - a| := by
      apply taylorError_le_of_deriv_bound
      · intro u hu
        exact (hd₂ u (edge_segment_bound htr hu)).differentiableAt
      · intro u hu
        have hur := edge_segment_bound htr hu
        rw [(hd₂ u hur).deriv, sub_zero]
        exact (hbound u hur).2
    simpa only [taylorError, zero_mul, sub_zero] using haux

theorem uniform_edge_estimates {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ : ℝ → ℝ} (h : Generating F U Ω L)
    (hg : InvariantGraph F γ) (hm : GeneratesGraph F γ Ω L)
    (hc : ContDiff ℝ 1 γ) (hf : Continuous (successor F γ)) (hl : Lift (successor F γ)) :
    let f := successor F γ
    ∃ B r : ℝ, 1 ≤ B ∧ 0 < r ∧ ∀ x : ℝ,
      |r₁₂ L (x, f x)| ≤ B ∧ |r₂₂ L (x, f x) + deriv γ (f x)| ≤ B ∧
      ∀ X : ℝ, |X - f x| ≤ r →
      |taylorError (fun z => r₁ L (x,z)) (f x) X (r₁₂ L (x,f x))| ≤ B*(X-f x)^2 ∧
      |taylorError (fun z => r₂ L (x,z)) (f x) X (r₂₂ L (x,f x))| ≤ B*(X-f x)^2 := by
  let f := successor F γ
  have hL : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have h₁ := edge_reg_first h hL
  have h₂ := edge_reg_second h hL
  have h₁₂ := edge_reg_second h h₁
  have h₂₂ := edge_reg_second h h₂
  have h₁₂₂ := edge_reg_second h h₁₂
  have h₂₂₂ := edge_reg_second h h₂₂
  have hs : IsOpen (edgeEmbed ⁻¹' Ω) := h.op.preimage edge_embed_continuous
  have hgraph : ∀ x : ℝ, (x, f x) ∈ edgeEmbed ⁻¹' Ω :=
    fun x => (hm x).1
  obtain ⟨B, r, hB, hr, hbound⟩ :=
    edge_uniform_tube hs hf hl hgraph
      (edge_budget_continuous h₁₂ h₂₂ h₁₂₂ h₂₂₂ hc)
      (edge_domain_periodic h)
      (edge_budget_periodic h₁₂ h₂₂ h₁₂₂ h₂₂₂ hc hg.2.1)
  simp only [edgeBudget, max_le_iff] at hbound
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨B, r, hB, hr, ?_⟩
  intro x
  have hx := hbound x (f x) (by
    change |f x - f x| ≤ r
    simpa only [sub_self, abs_zero] using hr.le)
  refine ⟨hx.2.1.1, hx.2.1.2, ?_⟩
  intro X hX
  constructor
  · refine edge_quadratic (G := edgeD₁ L) (x := x)
      h₁.1 h₁₂.1 hB₀ hX ?_
    intro t ht
    have hb := hbound x t ht
    exact ⟨hb.1, hb.2.2.1⟩
  · refine edge_quadratic (G := edgeD₂ L) (x := x)
      h₂.1 h₂₂.1 hB₀ hX ?_
    intro t ht
    have hb := hbound x t ht
    exact ⟨hb.1, hb.2.2.2⟩

end TwistBand
