-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Atlas

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma atlas_bracket {T : Set ℝ} (hT : IsOpen T)
    {g : ℝ → ℝ} (hg : ContinuousOn g T) (hinj : InjOn g T)
    {t : ℝ} (ht : t ∈ T) :
    ∃ l ∈ T, ∃ r ∈ T, g l < g t ∧ g t < g r ∧
      Icc (g l) (g r) ⊆ g '' T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT t ht
  let l := t - ε / 2
  let r := t + ε / 2
  have hlt : l < t := by
    dsimp [l]
    linarith
  have htr : t < r := by
    dsimp [r]
    linarith
  have hlr := hlt.trans htr
  have hsub : Icc l r ⊆ T := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hx₁, hx₂⟩ := hx
    dsimp [l, r] at hx₁ hx₂
    constructor <;> linarith
  have hl : l ∈ T := hsub ⟨le_rfl, hlr.le⟩
  have hr : r ∈ T := hsub ⟨hlr.le, le_rfl⟩
  have hleft : Icc l t ⊆ T := by
    intro x hx
    exact hsub ⟨hx.1, hx.2.trans htr.le⟩
  have hright : Icc t r ⊆ T := by
    intro x hx
    exact hsub ⟨hlt.le.trans hx.1, hx.2⟩
  have hnl : g l ∉ g '' Icc t r := by
    rintro ⟨x, hx, he⟩
    have hxl : x = l := hinj (hright hx) hl he
    subst x
    exact hlt.not_ge hx.1
  have hnr : g r ∉ g '' Icc l t := by
    rintro ⟨x, hx, he⟩
    have hxr : x = r := hinj (hleft hx) hr he
    subst x
    exact htr.not_ge hx.2
  rcases le_total (g l) (g r) with h | h
  · refine ⟨l, hl, r, hr, ?_, ?_, ?_⟩
    · apply lt_of_not_ge
      intro h'
      apply hnl
      exact intermediate_value_Icc htr.le (hg.mono hright) ⟨h', h⟩
    · apply lt_of_not_ge
      intro h'
      apply hnr
      exact intermediate_value_Icc hlt.le (hg.mono hleft) ⟨h, h'⟩
    · intro v hv
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hlr.le (hg.mono hsub) hv
      exact ⟨x, hsub hx, he⟩
  · refine ⟨r, hr, l, hl, ?_, ?_, ?_⟩
    · apply lt_of_not_ge
      intro h'
      apply hnr
      exact intermediate_value_Icc' hlt.le (hg.mono hleft) ⟨h', h⟩
    · apply lt_of_not_ge
      intro h'
      apply hnl
      exact intermediate_value_Icc' htr.le (hg.mono hright) ⟨h, h'⟩
    · intro v hv
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hlr.le (hg.mono hsub) hv
      exact ⟨x, hsub hx, he⟩

private lemma atlas_chart_image_mem_nhds
    {F : Plane → Plane} {D : Set ℝ} {U : Set Plane} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) (a : Atlas F D γ) (ρ : ℝ → ℝ)
    (hc : a.Compatible ρ) (i : D)
    {z : Plane} (hz : z ∈ cylinder (a.T i)) :
    a.Φ i '' cylinder (a.T i) ∈ 𝓝 (a.Φ i z) := by
  have hsub : a.T i ⊆ a.steps := Set.subset_iUnion a.T i
  have hD (t : ℝ) (ht : t ∈ a.T i) : ρ t ∈ D :=
    hc.1.1 (hsub ht)
  let g : ℝ → ℝ := fun t => (a.Φ i (0,t)).2
  have hg : ContinuousOn g (a.T i) := by
    have hline : Continuous (fun t : ℝ => ((0 : ℝ), t)) := by
      fun_prop
    have hmaps : MapsTo (fun t : ℝ => ((0 : ℝ), t))
        (a.T i) (cylinder (a.T i)) := by
      intro t ht
      exact ht
    have hcont : ContinuousOn (a.Φ i) (cylinder (a.T i)) := by
      intro w hw
      exact ((a.chart i).analytic w hw).continuousAt.continuousWithinAt
    exact (hcont.comp hline.continuousOn hmaps).snd
  have hzero (t : ℝ) (ht : t ∈ a.T i) : g t = γ (ρ t) 0 := by
    change (a.Φ i (0,t)).2 = γ (ρ t) 0
    rw [(hc.2 i t ht).2 0, a.norm i t ht]
  have hinj : InjOn g (a.T i) := by
    intro s hs t ht he
    rw [hzero s hs, hzero t ht] at he
    exact hc.1.2.1 (hsub hs) (hsub ht)
      ((b.order 0).injOn (hD s hs) (hD t ht) he)
  have hreflect (x c d : ℝ) (hc' : c ∈ D) (hd : d ∈ D)
      (h : γ c x < γ d x) : c < d := by
    apply lt_of_not_ge
    intro hdc
    exact h.not_ge ((b.order x).monotoneOn hd hc' hdc)
  have ht : z.2 ∈ a.T i := hz
  obtain ⟨l, hl, r, hr, hlt, htr, hI⟩ :=
    atlas_bracket (a.chart i).interval.op hg hinj ht
  rw [hzero l hl, hzero z.2 ht] at hlt
  rw [hzero z.2 ht, hzero r hr] at htr
  have hlt' : ρ l < ρ z.2 :=
    hreflect 0 _ _ (hD l hl) (hD z.2 ht) hlt
  have htr' : ρ z.2 < ρ r :=
    hreflect 0 _ _ (hD z.2 ht) (hD r hr) htr
  have hzγ : (a.Φ i z).2 = γ (ρ z.2) (a.Φ i z).1 :=
    (hc.2 i z.2 ht).2 z.1
  have hzband : a.Φ i z ∈ leafMap γ '' cylinder D := by
    refine ⟨((a.Φ i z).1, ρ z.2), hD z.2 ht, ?_⟩
    apply Prod.ext
    · rfl
    · exact hzγ.symm
  have hcont (c : ℝ) (h : c ∈ D) :
      Continuous (fun w : Plane => γ c w.1) :=
    (b.leaf c h).1.comp continuous_fst
  have hlo : {w : Plane | γ (ρ l) w.1 < w.2} ∈ 𝓝 (a.Φ i z) := by
    apply (isOpen_lt (hcont _ (hD l hl)) continuous_snd).mem_nhds
    change γ (ρ l) (a.Φ i z).1 < (a.Φ i z).2
    rw [hzγ]
    exact b.order _ (hD l hl) (hD z.2 ht) hlt'
  have hhi : {w : Plane | w.2 < γ (ρ r) w.1} ∈ 𝓝 (a.Φ i z) := by
    apply (isOpen_lt continuous_snd (hcont _ (hD r hr))).mem_nhds
    change (a.Φ i z).2 < γ (ρ r) (a.Φ i z).1
    rw [hzγ]
    exact b.order _ (hD z.2 ht) (hD r hr) htr'
  refine mem_of_superset
    (inter_mem (b.openBand.mem_nhds hzband) (inter_mem hlo hhi)) ?_
  rintro w ⟨⟨⟨x, c⟩, hcd, rfl⟩, hlow, hhigh⟩
  change c ∈ D at hcd
  change γ (ρ l) x < γ c x at hlow
  change γ c x < γ (ρ r) x at hhigh
  have hlc : ρ l < c := hreflect x _ _ (hD l hl) hcd hlow
  have hcr : c < ρ r := hreflect x _ _ hcd (hD r hr) hhigh
  have hmem : γ c 0 ∈ Icc (g l) (g r) := by
    rw [hzero l hl, hzero r hr]
    exact ⟨(b.order 0 (hD l hl) hcd hlc).le,
      (b.order 0 hcd (hD r hr) hcr).le⟩
  obtain ⟨s, hs, he⟩ := hI hmem
  rw [hzero s hs] at he
  have hec : ρ s = c := (b.order 0).injOn (hD s hs) hcd he
  obtain ⟨y, hy⟩ := (a.chart i).onto s hs x
  refine ⟨(y,s), hs, ?_⟩
  apply Prod.ext
  · exact hy
  · change (a.Φ i (y,s)).2 = γ c x
    rw [(hc.2 i s hs).2 y, hec, hy]

private lemma atlas_injOn
    {F : Plane → Plane} {D : Set ℝ} {U : Set Plane} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) (a : Atlas F D γ) (ρ : ℝ → ℝ)
    (hc : a.Compatible ρ) (Φ : Plane → Plane) (hm : a.Matches Φ)
    (hleaf : ∀ t ∈ a.steps, ∀ y,
      (Φ (y,t)).2 = γ (ρ t) (chartBase Φ t y)) :
    InjOn Φ (cylinder a.steps) := by
  rintro ⟨y,t⟩ ht ⟨v,s⟩ hs he
  change t ∈ a.steps at ht
  change s ∈ a.steps at hs
  have hfst : chartBase Φ t y = chartBase Φ s v :=
    congrArg Prod.fst he
  have hsnd : (Φ (y,t)).2 = (Φ (v,s)).2 :=
    congrArg Prod.snd he
  rw [hleaf t ht y, hleaf s hs v, hfst] at hsnd
  have hρ : ρ t = ρ s :=
    (b.order (chartBase Φ s v)).injOn (hc.1.1 ht) (hc.1.1 hs) hsnd
  have hts : t = s := hc.1.2.1 ht hs hρ
  subst s
  obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
  have hy : (y,t) ∈ cylinder (a.T i) := hti
  have hv : (v,t) ∈ cylinder (a.T i) := hti
  obtain ⟨Ψ, _, hleft⟩ := (a.chart i).inverse
  have he' : a.Φ i (y,t) = a.Φ i (v,t) :=
    (hm i hy).symm.trans (he.trans (hm i hv))
  calc
    (y,t) = Ψ (a.Φ i (y,t)) := (hleft hy).symm
    _ = Ψ (a.Φ i (v,t)) := congrArg Ψ he'
    _ = (v,t) := hleft hv

private lemma atlas_analytic_inverse
    {F : Plane → Plane} {D : Set ℝ} {U : Set Plane} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) (a : Atlas F D γ) (ρ : ℝ → ℝ)
    (hc : a.Compatible ρ) (Φ : Plane → Plane) (hm : a.Matches Φ)
    (hinj : InjOn Φ (cylinder a.steps)) :
    ∃ Ψ : Plane → Plane, AnalyticOnNhd ℝ Ψ (Φ '' cylinder a.steps) ∧
      LeftInvOn Ψ Φ (cylinder a.steps) := by
  classical
  have hex : ∃ Ψ : Plane → Plane, LeftInvOn Ψ Φ (cylinder a.steps) :=
    ⟨_, hinj.leftInvOn_invFunOn⟩
  obtain ⟨Ψ, hΨ⟩ := hex
  refine ⟨Ψ, ?_, hΨ⟩
  rintro w ⟨z, hz, rfl⟩
  change z.2 ∈ a.steps at hz
  obtain ⟨i, hti⟩ := Set.mem_iUnion.mp hz
  have hzi : z ∈ cylinder (a.T i) := hti
  have hsub : a.T i ⊆ a.steps := Set.subset_iUnion a.T i
  obtain ⟨ψ, hψa, hψ⟩ := (a.chart i).inverse
  rw [hm i hzi]
  have heq : ψ =ᶠ[𝓝 (a.Φ i z)] Ψ := by
    filter_upwards [atlas_chart_image_mem_nhds b a ρ hc i hzi] with u hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hvs : v ∈ cylinder a.steps := hsub (show v.2 ∈ a.T i from hv)
    calc
      ψ (a.Φ i v) = v := hψ hv
      _ = Ψ (Φ v) := (hΨ hvs).symm
      _ = Ψ (a.Φ i v) := congrArg Ψ (hm i hv)
  exact (hψa (a.Φ i z) ⟨z, hzi, rfl⟩).congr heq

theorem atlas_chart {F : Plane → Plane} {D : Set ℝ} {U : Set Plane} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) (a : Atlas F D γ) (ρ : ℝ → ℝ)
    (hc : a.Compatible ρ) (hi : Interval a.steps) (Φ : Plane → Plane)
    (ha : AnalyticOnNhd ℝ Φ (cylinder a.steps)) (hm : a.Matches Φ) :
    FrequencyChart F D γ a.steps Φ := by
  have hpoint (i : D) (t : ℝ) (ht : t ∈ a.T i) (y : ℝ) :
      Φ (y,t) = a.Φ i (y,t) :=
    hm i (show (y,t) ∈ cylinder (a.T i) from ht)
  have hbase (i : D) (t : ℝ) (ht : t ∈ a.T i) :
      chartBase Φ t = chartBase (a.Φ i) t := by
    funext y
    exact congrArg Prod.fst (hpoint i t ht y)
  have hleaf : ∀ t ∈ a.steps, ∀ y,
      (Φ (y,t)).2 = γ (ρ t) (chartBase Φ t y) := by
    intro t ht y
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
    rw [hpoint i t hti y, hbase i t hti]
    exact (hc.2 i t hti).2 y
  have hinj := atlas_injOn b a ρ hc Φ hm hleaf
  refine ⟨hi, ha, atlas_analytic_inverse b a ρ hc Φ hm hinj,
    ⟨ρ, hc.1, hleaf⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
    rw [hbase i t hti]
    exact (a.chart i).degree t hti
  · intro t ht
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
    rw [hbase i t hti]
    exact (a.chart i).onto t hti
  · intro t ht y
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
    rw [hbase i t hti]
    exact (a.chart i).speed t hti y
  · intro t ht y
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp ht
    rw [hpoint i t hti y, hpoint i t hti (y+t)]
    exact (a.chart i).dynamics t hti y

end TwistBand
