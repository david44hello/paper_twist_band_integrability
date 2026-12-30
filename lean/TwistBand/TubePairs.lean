-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control
public import TwistBand.GraphSucc

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff

theorem uniform_pairs {F : Plane → Plane} {Ω : Set ComplexPlane}
    {G : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ} {V : ℝ → ℂ → ℂ} {r : ℝ → ℝ}
    (hv : BaseConjugacy (successor F γ) α u) (hn : nearAxes V u r)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, ∀ z : ComplexPlane,
       dist z (edgeEmbed (x,successor F γ x)) ≤ d →
       z ∈ Ω ∧ ‖G z - G (edgeEmbed (x,successor F γ x))‖ ≤ ε)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), fits Ω (V s) α (r s) ∧ ∀ z ∈ strip (r s),
      ‖G (V s z,V s (z+α)) - G (edgeEmbed (u z.re,u (z.re+α)))‖ ≤ ε := by
  obtain ⟨d, hd, hTube⟩ := ht ε he
  filter_upwards [hn d hd] with s hs
  have hpair : ∀ z ∈ strip (r s),
      (V s z, V s (z + α)) ∈ Ω ∧
      ‖G (V s z, V s (z + α)) - G (edgeEmbed (u z.re, u (z.re + α)))‖ ≤ ε := by
    intro z hz
    have hz' : z + (α : ℂ) ∈ strip (r s) := by
      simpa only [strip, Set.mem_setOf_eq, Complex.add_im, Complex.ofReal_im,
        add_zero] using hz
    have hp := hTube (u z.re) (V s z, V s (z + α))
    rw [hv.2.2.2 z.re] at hp
    apply hp
    change max (dist (V s z) (u z.re : ℂ))
      (dist (V s (z + α)) (u (z.re + α) : ℂ)) ≤ d
    rw [dist_eq_norm, dist_eq_norm]
    refine max_le (hs z hz) ?_
    simpa only [Complex.add_re, Complex.ofReal_re] using hs (z + α) hz'
  exact ⟨fun z hz => (hpair z hz).1, fun z hz => (hpair z hz).2⟩

end TwistBand
