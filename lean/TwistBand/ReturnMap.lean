-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.ReturnMap

private theorem period_pos : 0 < period := by
  unfold period
  exact mul_pos (by norm_num) Real.pi_pos

/-- The positive lower slope bound and surjectivity make the conjugating
lift an order isomorphism. In particular both directions are continuous. -/
private theorem orderedConjugacy {f V : ℝ → ℝ} {α : ℝ}
    (hV : BaseConjugacy f α V) :
    ∃ v : ℝ ≃o ℝ, BaseConjugacy f α v := by
  have hm : StrictMono V := by
    obtain ⟨m, M, hm, _, hs⟩ := hV.2.1
    intro x y hxy
    exact sub_pos.mp
      (lt_of_lt_of_le (mul_pos hm (sub_pos.mpr hxy)) (hs x y hxy.le).1)
  refine ⟨StrictMono.orderIsoOfSurjective V hm hV.2.2.1, ?_⟩
  rw [StrictMono.coe_orderIsoOfSurjective]
  exact hV

/-- Conjugacies with a common step force weak comparisons in both
directions between the two lifted successors. Irrationality is unnecessary
for this part. -/
private theorem successorComparisons {f g : ℝ → ℝ} {α : ℝ}
    {v w : ℝ ≃o ℝ}
    (hv : BaseConjugacy f α v) (hw : BaseConjugacy g α w) :
    (∃ x : ℝ, f x ≤ g x) ∧ (∃ x : ℝ, g x ≤ f x) := by
  let u : ℝ → ℝ := fun y => v.symm (w y)
  have hu (y : ℝ) : v (u y) = w y := v.apply_symm_apply (w y)
  have hu_period (y : ℝ) : u (y + period) = u y + period := by
    apply v.injective
    rw [hu, hw.1 y, hv.1 (u y), hu]

  -- The phase difference descends to the circle.
  let d : ℝ → ℝ := fun y => u y - y
  have hd : Continuous d :=
    (v.symm.continuous.comp w.continuous).sub continuous_id
  have hp : Function.Periodic d period := by
    intro y
    change u (y + period) - (y + period) = u y - y
    rw [hu_period, add_sub_add_right_eq_sub]

  -- Compactness of the range gives genuine global extrema.
  have hk : IsCompact (Set.range d) :=
    hp.compact_of_continuous period_pos.ne' hd
  obtain ⟨_, ⟨z, rfl⟩, hmin⟩ :=
    hk.exists_isLeast (Set.range_nonempty d)
  obtain ⟨_, ⟨y, rfl⟩, hmax⟩ :=
    hk.exists_isGreatest (Set.range_nonempty d)

  -- Express both successors in the same increasing coordinate.
  have hf (t : ℝ) : f (w t) = v (u t + α) :=
    (congrArg f (hu t).symm).trans (hv.2.2.2 (u t))
  have hg (t : ℝ) : g (w t) = v (u (t + α)) :=
    (hw.2.2.2 t).trans (hu (t + α)).symm

  constructor
  · refine ⟨w z, ?_⟩
    rw [hf, hg]
    apply v.monotone
    have hz : d z ≤ d (z + α) := hmin ⟨z + α, rfl⟩
    change u z - z ≤ u (z + α) - (z + α) at hz
    linarith only [hz]
  · refine ⟨w y, ?_⟩
    rw [hg, hf]
    apply v.monotone
    have hy : d (y + α) ≤ d y := hmax ⟨y + α, rfl⟩
    change u (y + α) - (y + α) ≤ u y - y at hy
    linarith only [hy]

/-- Strict vertical twist converts the successor comparisons into
opposite weak inequalities between the graph heights. -/
private theorem graphIntersection
    {F : Plane → Plane} {U : Set Plane} {γ δ : ℝ → ℝ}
    {α : ℝ} {v w : ℝ ≃o ℝ}
    (hF : IsVerticalTwist F U)
    (hγ : InvariantGraph F γ) (hδ : InvariantGraph F δ)
    (hγU : ∀ x : ℝ, (x, γ x) ∈ U)
    (hδU : ∀ x : ℝ, (x, δ x) ∈ U)
    (hv : BaseConjugacy (successor F γ) α v)
    (hw : BaseConjugacy (successor F δ) α w) :
    ∃ x : ℝ, γ x = δ x := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := successorComparisons hv hw
  have ha' : γ a ≤ δ a := by
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge ha)
      (hF a (δ a) (γ a) (hδU a) (hγU a) hlt)
  have hb' : δ b ≤ γ b := by
    apply le_of_not_gt
    intro hlt
    exact (not_lt_of_ge hb)
      (hF b (γ b) (δ b) (hγU b) (hδU b) hlt)
  exact intermediate_value_univ₂ hγ.1 hδ.1 ha' hb'

/-- A continuous periodic function vanishing on a forward irrational
rotation orbit vanishes everywhere. -/
theorem periodicZeroOfOrbit {α : ℝ} {u : ℝ → ℝ}
    (hα : Irrational (α / period))
    (hu : Continuous u)
    (hp : Function.Periodic u period)
    (horbit : ∀ n : ℕ, u (n • α) = 0) :
    ∀ t : ℝ, u t = 0 := by
  letI : Fact (0 < period) := ⟨period_pos⟩

  -- Mathlib's [irrational rotation theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Instances/AddCircle/DenseSubgroup.html)
  -- gives density of the integer multiples.
  have hdZ : DenseRange (fun n : ℤ => n • (α : AddCircle period)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hα

  -- On a [compact group](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Topology/Algebra/Group/SubmonoidClosure.html)
  -- the natural multiples have the same closure.
  have hd : DenseRange (fun n : ℕ => n • (α : AddCircle period)) :=
    (denseRange_zsmul_iff_nsmul (x := (α : AddCircle period))).mp hdZ

  -- Descend u to the quotient and use the quotient topology.
  have hlift : Continuous hp.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples period)).continuous_iff.mpr
    exact hu

  have heq : hp.lift = fun _ => (0 : ℝ) := by
    refine hd.equalizer hlift continuous_const ?_
    funext n
    change hp.lift (n • (α : AddCircle period)) = 0
    rw [← AddCircle.coe_nsmul period, hp.lift_coe]
    exact horbit n

  intro t
  exact (hp.lift_coe t).symm.trans (congrFun heq (t : AddCircle period))

/-- A common point of two invariant graphs has a common forward image. -/
private theorem graphAgreementStep
    {F : Plane → Plane} {γ δ : ℝ → ℝ}
    (hγ : InvariantGraph F γ) (hδ : InvariantGraph F δ)
    {x : ℝ} (hx : γ x = δ x) :
    γ (successor F γ x) = δ (successor F γ x) := by
  rw [← hγ.2.2 x]
  unfold successor
  rw [hx]
  exact hδ.2.2 x

/-- Agreement at one point propagates along the forward orbit.
Continuity and irrational density then give equality everywhere. -/
private theorem graphAgreementOfIntersection
    {F : Plane → Plane} {γ δ : ℝ → ℝ}
    {α : ℝ} {v : ℝ ≃o ℝ}
    (hγ : InvariantGraph F γ) (hδ : InvariantGraph F δ)
    (hv : BaseConjugacy (successor F γ) α v)
    (hα : Irrational (α / period))
    (hint : ∃ x : ℝ, γ x = δ x) :
    γ = δ := by
  obtain ⟨x, hx⟩ := hint
  obtain ⟨y, rfl⟩ := v.surjective x

  -- Work in the rotation coordinate with the intersection at time zero.
  have horbit : ∀ n : ℕ, γ (v (y + n • α)) = δ (v (y + n • α)) := by
    intro n
    induction n with
    | zero =>
      simpa only [zero_smul, add_zero] using hx
    | succ n ih =>
      have hstep := graphAgreementStep hγ hδ ih
      rw [hv.2.2.2 (y + n • α)] at hstep
      rw [succ_nsmul, ← add_assoc]
      exact hstep

  let u : ℝ → ℝ := fun t => γ (v (y + t)) - δ (v (y + t))
  have hu : Continuous u := by
    have hshift : Continuous (fun t : ℝ => y + t) :=
      continuous_const.add continuous_id
    have hbase := v.continuous.comp hshift
    exact (hγ.1.comp hbase).sub (hδ.1.comp hbase)

  have hp : Function.Periodic u period := by
    intro t
    dsimp only [u]
    rw [← add_assoc y t period, hv.1 (y + t),
      hγ.2.1 (v (y + t)), hδ.2.1 (v (y + t))]

  have hall : ∀ t : ℝ, u t = 0 :=
    periodicZeroOfOrbit hα hu hp
      (fun n => sub_eq_zero.mpr (horbit n))

  funext x
  obtain ⟨z, rfl⟩ := v.surjective x
  have hz := hall (z - y)
  dsimp only [u] at hz
  rw [add_comm y (z - y), sub_add_cancel] at hz
  exact sub_eq_zero.mp hz

/-- GraphMatch, at the end of §6.

Two invariant graphs contained in the vertical twist domain coincide
whenever their lifted base dynamics are conjugate to translation by
the same irrational step. -/
theorem GraphMatch
    {F : Plane → Plane} {U : Set Plane}
    {γ δ V W : ℝ → ℝ} {α : ℝ}
    (hF : IsVerticalTwist F U)
    (hγ : InvariantGraph F γ)
    (hδ : InvariantGraph F δ)
    (hγU : ∀ x : ℝ, (x, γ x) ∈ U)
    (hδU : ∀ x : ℝ, (x, δ x) ∈ U)
    (hV : BaseConjugacy (successor F γ) α V)
    (hW : BaseConjugacy (successor F δ) α W)
    (hα : Irrational (α / period)) :
    γ = δ := by
  obtain ⟨v, hv⟩ := orderedConjugacy hV
  obtain ⟨w, hw⟩ := orderedConjugacy hW
  have hint := graphIntersection hF hγ hδ hγU hδU hv hw
  exact graphAgreementOfIntersection hγ hδ hv hα hint

-- The proof uses mathlib's density theorems directly.

end TwistBand.ReturnMap
