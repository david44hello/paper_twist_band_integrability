-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem weighted_fields (hm : 1 ≤ M) (hh : good α r d M a)
    (ha : Joint.Field α r d a) (hA : Joint.Field α r d A) (hH : Joint.Field α r d H) :
    Joint.Field α r d (weighted a A H) ∧ Joint.Field α r d (inverse a) := by
  have hpos : 0 < M⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have hne : ∀ z ∈ closedBox α r d, Function.uncurry a z ≠ 0 := by
    intro z hz
    have hre : 0 < (a z.1 z.2).re :=
      lt_of_lt_of_le hpos (hh z hz).1
    change a z.1 z.2 ≠ 0
    intro he
    simp [he] at hre
  have hi : Joint.Field α r d (inverse a) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (ha.analytic z hz).inv (hne z hz)
    · intro t ht y
      exact congrArg (fun c : ℂ => c⁻¹) (ha.per t ht y)
    · intro z hz
      simp only [inverse, ha.real z hz, map_inv₀]
  refine ⟨⟨?_, ?_, ?_⟩, hi⟩
  · intro z hz
    change AnalyticAt ℂ
      (fun p : ComplexPlane => (H p.1 p.2 - A p.1 p.2) / a p.1 p.2) z
    simp only [div_eq_mul_inv]
    exact ((hH.analytic z hz).sub (hA.analytic z hz)).mul (hi.analytic z hz)
  · intro t ht y
    have pa := ha.per t ht y
    have pA := hA.per t ht y
    have pH := hH.per t ht y
    simp only [sectionAt] at pa pA pH
    simp only [sectionAt, weighted, pa, pA, pH]
  · intro z hz
    simp only [weighted, hH.real z hz, hA.real z hz, ha.real z hz,
      map_div₀, map_sub]

end Normalize

end TwistBand
