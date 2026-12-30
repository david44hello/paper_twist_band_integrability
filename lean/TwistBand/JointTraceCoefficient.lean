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
theorem coefficient_near {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane}
    {L : ComplexPlane → ℂ} {γ u : ℝ → ℝ} {α : ℝ}
    (h : Generating F U Ω L) (he : GeneratesGraph F γ Ω L)
    (hc : Continuous (successor F γ)) (hl : Lift (successor F γ))
    (hu : PositiveSpeed u) (hv : BaseConjugacy (successor F γ) α u) :
    let a := fun y : ℝ => deriv u y * deriv u (y+α) * Row.r₁₂ L (u y,u (y+α))
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, ∀ V : Fn, Fixed.near u r δ V → ∀ z ∈ strip r,
        ‖coeff L V α z - Complex.ofReal (a z.re)‖ ≤ ε := by
  dsimp only
  intro ε hε
  obtain ⟨_, _, _, hreal, B, hB, hbound⟩ :=
    coeff_trace_laws h he hv hu
  have hnorm (x : ℝ) (hx : |x| ≤ B) : ‖(x : ℂ)‖ ≤ B := by
    simpa [Real.norm_eq_abs] using hx
  have hC : 0 < 3 * (B + 1)^2 := by positivity
  let η : ℝ := min 1 (ε / (3 * (B + 1)^2))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hC)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hscale : η * (3 * (B + 1)^2) ≤ ε :=
    (le_div_iff₀ hC).mp (min_le_right _ _)
  have hreg : edgeReg Ω L :=
    ⟨h.holomorphic, fun p hp => (h.periodic p hp).2.2⟩
  have hmixed : edgeReg Ω (edgeD₂ (edgeD₁ L)) :=
    edge_reg_second h (edge_reg_first h hreg)
  obtain ⟨ρ, hρ, htube⟩ := complex_tube h he hc hl hmixed η hη
  refine ⟨min ρ η, lt_min hρ hη, ?_⟩
  intro r V hV z hz
  have hw : z + (α : ℂ) ∈ strip r := by
    simpa only [strip, Set.mem_setOf_eq, Complex.add_im,
      Complex.ofReal_im, add_zero] using hz
  obtain ⟨hzv, hzd⟩ := hV z hz
  have hwnear := hV (z + (α : ℂ)) hw
  rw [Complex.add_re, Complex.ofReal_re] at hwnear
  obtain ⟨hwv, hwd⟩ := hwnear
  have hpair := htube (u z.re) (V z, V (z + α))
  rw [hv.2.2.2 z.re] at hpair
  have hd : dist (V z, V (z + α))
      (edgeEmbed (u z.re, u (z.re + α))) ≤ ρ := by
    change max (dist (V z) (u z.re : ℂ))
      (dist (V (z + α)) (u (z.re + α) : ℂ)) ≤ ρ
    simp only [dist_eq_norm]
    exact max_le (hzv.trans (min_le_left ρ η))
      (hwv.trans (min_le_left ρ η))
  have hmix : ‖L₁₂ L (V z) (V (z + α)) -
      L₁₂ L (u z.re) (u (z.re + α))‖ ≤ η :=
    (hpair hd).2
  rw [hreal z.re] at hmix
  have hprod := domain_product hη1
    (hnorm _ (hbound z.re).1)
    (hnorm _ (hbound (z.re + α)).1)
    (hnorm _ (hbound z.re).2)
    (hzd.trans (min_le_right ρ η))
    (hwd.trans (min_le_right ρ η))
    hmix
  simpa only [coeff, Complex.ofReal_mul] using hprod.trans hscale

end Joint

end TwistBand
