-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StepOrbit
public import TwistBand.LeafLabel
public import TwistBand.LeafRegion
public import TwistBand.RotationOrder
public import TwistBand.BandVertical
public import TwistBand.AnalyticBase
public import TwistBand.Action

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Family

variable {F Φ : Plane → Plane} {D T : Set ℝ} {γ : ℝ → ℝ → ℝ} {U : Set Plane}

def label (D : Set ℝ) (γ : ℝ → ℝ → ℝ) (Φ : Plane → Plane) (t : ℝ) :=
  leafThrough γ D (Φ (0,t))

theorem label_constant (h : Family F D γ T Φ) (b : Band F U D γ) :
    ∀ t ∈ T, ∀ y : ℝ, leafThrough γ D (Φ (y,t)) = label D γ Φ t := by
  obtain ⟨hc,loc,inv⟩ := label_properties b
  let l := leafThrough γ D
  have hφ : ContinuousOn (l ∘ Φ) (cylinder T) :=
    hc.comp h.analytic.continuousOn h.inside
  have hi {t : ℝ} (ht : t ∈ T) (y : ℝ) : Φ (y,t) ∈ Region.bandSet D γ :=
    h.inside (show (y,t) ∈ cylinder T from ht)
  have heq {t : ℝ} (ht : t ∈ T) (y : ℝ) :
      (Φ (y,t)).2 = γ (l (Φ (y,t))) (Φ (y,t)).1 := (loc _ (hi ht y)).2.symm
  have hshift {t : ℝ} (ht : t ∈ T) :
      Function.Periodic (fun y => l (Φ (y,t))) t := by
    intro y
    dsimp only
    rw [← h.dynamics t ht y]
    let c := l (Φ (y,t))
    have hm : c ∈ D := (loc _ (hi ht y)).1
    have horbit : F (Φ (y,t)) = (successor F (γ c) (Φ (y,t)).1,
        γ c (successor F (γ c) (Φ (y,t)).1)) := by
      let x := (Φ (y,t)).1
      have hpoint : Φ (y,t) = (x,γ c x) := Prod.ext rfl (heq ht y)
      exact (congrArg F hpoint).trans (Prod.ext rfl ((b.leaf c hm).2.2 x))
    rw [horbit]
    exact inv c hm _
  have hper {t : ℝ} (ht : t ∈ T) :
      Function.Periodic (fun y => l (Φ (y,t))) period := by
    intro y
    dsimp only
    rw [h.periodic t ht y]
    let c := l (Φ (y,t))
    have hm : c ∈ D := (loc _ (hi ht y)).1
    have hx : (Φ (y,t)).2 = γ c ((Φ (y,t)).1+period) :=
      (heq ht y).trans ((b.leaf c hm).2.1 _).symm
    rw [hx]
    exact inv c hm _
  have hzero : ContinuousOn (fun z : Plane => l (Φ (0,z.2))) (cylinder T) :=
    hφ.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hx => hx)
  have hsame : EqOn (l ∘ Φ) (fun z : Plane => l (Φ (0,z.2))) (cylinder T) := by
    apply BandGlue.eqOn_of_irrational_steps (h.interval.op.preimage continuous_snd) hφ hzero
    rintro ⟨y,t⟩ ht ht'
    have htcont : Continuous (fun v : ℝ => l (Φ (v,t))) :=
      hφ.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ht)
    exact constant_displacement _ t htcont (hper ht) (hshift ht) ht' y
  exact fun t ht y => hsame (show (y,t) ∈ cylinder T from ht)

theorem label_facts (h : Family F D γ T Φ) (b : Band F U D γ) :
    ContinuousOn (label D γ Φ) T ∧ MapsTo (label D γ Φ) T D ∧
    ∀ t ∈ T, ∀ y, (Φ (y,t)).2 = γ (label D γ Φ t) (chartBase Φ t y) := by
  obtain ⟨hc,loc,_⟩ := label_properties b
  have hφ := hc.comp h.analytic.continuousOn h.inside
  refine ⟨hφ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ht),
    fun t ht => (loc _ (h.inside (show ((0:ℝ),t) ∈ cylinder T from ht))).1, ?_⟩
  intro t ht y
  have e := (loc _ (h.inside (show (y,t) ∈ cylinder T from ht))).2
  rw [h.label_constant b t ht y] at e
  exact e.symm

theorem base (h : Family F D γ T Φ) (b : Band F U D γ) (t : ℝ) (ht : t ∈ T) :
    BaseConjugacy (successor F (γ (label D γ Φ t))) t (chartBase Φ t) := by
  have hl : Lift (chartBase Φ t) := fun y => congrArg Prod.fst (h.periodic t ht y)
  have ha : AnalyticOnNhd ℝ (chartBase Φ t) univ := by
    intro y _
    have hp : AnalyticAt ℝ (fun x : ℝ => (x,t)) y := analyticAt_id.prod analyticAt_const
    have hc := AnalyticAt.comp (f := fun x : ℝ => (x,t)) (h.analytic (y,t) ht) hp
    exact AnalyticAt.comp (f := fun x : ℝ => Φ (x,t)) analyticAt_fst hc
  have hb := base_lift_bilipschitz _ ha (h.speed t ht) hl
  obtain ⟨e,he,_⟩ := slope_lift_homeomorph hb hl
  refine ⟨hl,hb,he ▸ e.surjective,?_⟩
  intro y
  have step := (h.label_facts b).2.2 t ht y
  unfold successor
  rw [← step]
  exact congrArg Prod.fst (h.dynamics t ht y)

theorem label_injective (h : Family F D γ T Φ) (b : Band F U D γ) :
    InjOn (label D γ Φ) T := by
  intro t ht s hs e
  have h₁ := h.base b t ht
  have h₂ := h.base b s hs
  rw [e] at h₁
  exact le_antisymm ((rotation_order h₁ h₂).1 (fun _ => le_rfl))
    ((rotation_order h₂ h₁).1 (fun _ => le_rfl))

theorem identified_center (h : Family F D γ T Φ) (tw : Twist F U) (b : Band F U D γ)
    {c α : ℝ} (hc : c ∈ D) (ht : α ∈ T) {v : ℝ → ℝ}
    (hv : BaseConjugacy (successor F (γ c)) α v) : label D γ Φ α = c := by
  have hm := (h.label_facts b).2.1 ht
  have hbase := h.base b α ht
  have horder (a d : ℝ) (ha : a ∈ D) (hd : d ∈ D) (had : a < d) (x : ℝ) :
      successor F (γ a) x < successor F (γ d) x :=
    twist_on_band tw b x (γ a x) (γ d x) ⟨(x,a),ha,rfl⟩ ⟨(x,d),hd,rfl⟩
      (b.order x ha hd had)
  rcases lt_trichotomy (label D γ Φ α) c with hlt|he|hgt
  · exact False.elim ((lt_irrefl _) ((rotation_order hbase hv).2 (horder _ _ hm hc hlt)))
  · exact he
  · exact False.elim ((lt_irrefl _) ((rotation_order hv hbase).2 (horder _ _ hc hm hgt)))

end Family

end TwistBand
