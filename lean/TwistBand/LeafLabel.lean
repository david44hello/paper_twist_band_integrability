-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Family
public import TwistBand.MomentumAnalytic
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem label_properties {F : Plane → Plane} {U : Set Plane} {D : Set ℝ}
    {γ : ℝ → ℝ → ℝ} (b : Band F U D γ) :
    ContinuousOn (leafThrough γ D) (Region.bandSet D γ) ∧
      (∀ p ∈ Region.bandSet D γ, leafThrough γ D p ∈ D ∧ γ (leafThrough γ D p) p.1 = p.2) ∧
      (∀ c ∈ D, ∀ x : ℝ, leafThrough γ D (x,γ c x) = c) := by
  have hinv : ∀ c ∈ D, ∀ x : ℝ, leafThrough γ D (x,γ c x) = c := by
    intro c hc x
    change Function.invFunOn (fun d => γ d x) D (γ c x) = c
    exact (b.order x).injOn.leftInvOn_invFunOn hc
  have hspec : ∀ p ∈ Region.bandSet D γ,
      leafThrough γ D p ∈ D ∧ γ (leafThrough γ D p) p.1 = p.2 := by
    intro p hp
    change p ∈ leafMap γ '' cylinder D at hp
    obtain ⟨⟨x, c⟩, hc, rfl⟩ := hp
    change c ∈ D at hc
    change leafThrough γ D (x, γ c x) ∈ D ∧
      γ (leafThrough γ D (x, γ c x)) x = γ c x
    rw [hinv c hc x]
    exact ⟨hc, rfl⟩
  refine ⟨?_, hspec, hinv⟩
  intro p hp
  let c := leafThrough γ D p
  have hc : c ∈ D := (hspec p hp).1
  have he : γ c p.1 = p.2 := (hspec p hp).2
  have hD : D ∈ 𝓝 c := b.interval.op.mem_nhds hc
  have hband : ∀ᶠ q in 𝓝 p, q ∈ Region.bandSet D γ :=
    b.openBand.mem_nhds hp
  apply ContinuousAt.continuousWithinAt
  change Tendsto (leafThrough γ D) (𝓝 p) (𝓝 c)
  apply tendsto_order.2
  constructor
  · intro a ha
    have hnear : D ∩ Ioi a ∈ 𝓝[<] c :=
      mem_nhdsWithin_of_mem_nhds (inter_mem hD (Ioi_mem_nhds ha))
    have hex : ∀ᶠ d in 𝓝[<] c, d ∈ (D ∩ Ioi a) ∩ Iio c :=
      inter_mem hnear self_mem_nhdsWithin
    obtain ⟨d, ⟨hd, had⟩, hdc⟩ := hex.exists
    change a < d at had
    change d < c at hdc
    have hlt : γ d p.1 < p.2 := by
      rw [← he]
      exact b.order p.1 hd hc hdc
    have hcont : Continuous (fun q : Plane => γ d q.1) :=
      (b.leaf d hd).1.comp continuous_fst
    have hsep : ∀ᶠ q in 𝓝 p, γ d q.1 < q.2 :=
      (isOpen_lt hcont continuous_snd).mem_nhds hlt
    filter_upwards [hband, hsep] with q hq hq'
    obtain ⟨hqD, heq⟩ := hspec q hq
    rw [← heq] at hq'
    exact had.trans (((b.order q.1).lt_iff_lt hd hqD).mp hq')
  · intro a ha
    have hnear : D ∩ Iio a ∈ 𝓝[>] c :=
      mem_nhdsWithin_of_mem_nhds (inter_mem hD (Iio_mem_nhds ha))
    have hex : ∀ᶠ d in 𝓝[>] c, d ∈ (D ∩ Iio a) ∩ Ioi c :=
      inter_mem hnear self_mem_nhdsWithin
    obtain ⟨d, ⟨hd, hda⟩, hcd⟩ := hex.exists
    change d < a at hda
    change c < d at hcd
    have hlt : p.2 < γ d p.1 := by
      rw [← he]
      exact b.order p.1 hc hd hcd
    have hcont : Continuous (fun q : Plane => γ d q.1) :=
      (b.leaf d hd).1.comp continuous_fst
    have hsep : ∀ᶠ q in 𝓝 p, q.2 < γ d q.1 :=
      (isOpen_lt continuous_snd hcont).mem_nhds hlt
    filter_upwards [hband, hsep] with q hq hq'
    obtain ⟨hqD, heq⟩ := hspec q hq
    rw [← heq] at hq'
    exact lt_trans (((b.order q.1).lt_iff_lt hqD hd).mp hq') hda

end TwistBand
