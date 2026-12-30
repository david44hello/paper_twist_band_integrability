-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Region

theorem patch_maps {F : Plane → Plane} {U : Set Plane} {D : Set ℝ} {γ : ℝ → ℝ → ℝ}
    (b : Band F U D γ) {c d : ℝ} (hc : c ∈ D) (hd : d ∈ D)
    (fiber : ∀ x p, p ∈ uIcc (γ c x) (γ d x) → ∃ t ∈ uIcc c d, t ∈ D ∧ γ t x = p)
    (tw : IsVerticalTwist F (bandSet D γ))
    (hf : StrictMono (successor F (γ c))) (hg : StrictMono (successor F (γ d)))
    (x y : ℝ) :
    patch (γ c) (γ d) x y ⊆ U ∧
    MapsTo F (patch (γ c) (γ d) x y) (patch (γ c) (γ d)
      (lo (successor F (γ c)) (successor F (γ d)) x)
      (hi (successor F (γ c)) (successor F (γ d)) y)) := by
  have hband (a i : ℝ) (hi : i ∈ D) : (a, γ i a) ∈ bandSet D γ :=
    ⟨(a, i), hi, rfl⟩
  have hbase (a : ℝ) :
      MonotoneOn (fun i => successor F (γ i) a) D := by
    intro i hi j hj hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact (tw a (γ i a) (γ j a) (hband a i hi) (hband a j hj)
        (b.order a hi hj hlt)).le
    · subst j
      exact le_rfl
  constructor
  · rintro ⟨a, p⟩ ⟨_, hp⟩
    obtain ⟨t, _, ht, htp⟩ := fiber a p hp
    subst p
    exact b.inside t ht a
  · rintro ⟨a, p⟩ ⟨ha, hp⟩
    obtain ⟨t, hcd, ht, htp⟩ := fiber a p hp
    subst p
    change a ∈ Icc x y at ha
    change successor F (γ t) a ∈
        Icc (min (successor F (γ c) x) (successor F (γ d) x))
          (max (successor F (γ c) y) (successor F (γ d) y)) ∧
      (F (a, γ t a)).2 ∈
        uIcc (γ c (successor F (γ t) a)) (γ d (successor F (γ t) a))
    rw [(b.leaf t ht).2.2 a]
    have hv := (b.order (successor F (γ t) a)).monotoneOn
    have hb := hbase a
    rcases le_total c d with h | h
    · rw [uIcc_of_le h] at hcd
      rw [uIcc_of_le (hv hc hd h)]
      refine ⟨⟨?_, ?_⟩, hv hc ht hcd.1, hv ht hd hcd.2⟩
      · exact le_trans (min_le_left _ _)
          ((hf.monotone ha.1).trans (hb hc ht hcd.1))
      · exact le_trans ((hb ht hd hcd.2).trans (hg.monotone ha.2))
          (le_max_right _ _)
    · rw [uIcc_of_ge h] at hcd
      rw [uIcc_of_ge (hv hd hc h)]
      refine ⟨⟨?_, ?_⟩, hv hd ht hcd.1, hv ht hc hcd.2⟩
      · exact le_trans (min_le_right _ _)
          ((hg.monotone ha.1).trans (hb hd ht hcd.1))
      · exact le_trans ((hb ht hc hcd.2).trans (hf.monotone ha.2))
          (le_max_left _ _)

end TwistBand
