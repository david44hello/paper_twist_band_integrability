-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TiltUpdate
public import TwistBand.SlabLift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt
open Division Spectral
open scoped ComplexConjugate
open Joint Projected
variable {α r r' d d' ν ν' δ a b c M e η v x : ℝ} {A R H W V B : Trial} {t : ℂ}
  {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {L : ComplexPlane → ℂ}
  {γ : ℝ → ℝ → ℝ} {S : Set ℝ} {N q : ℕ} {n i : ℤ}
theorem half_neighbors {y : ℂ} (hy : (y,t) ∈ box α r d 1) :
    (y+t/2,t) ∈ box α r d (1/2) ∧ (y-t/2,t) ∈ box α r d (1/2) ∧
    (y,t) ∈ box α r d 0 ∧ (y+t,t) ∈ box α r d 0 ∧ (y-t,t) ∈ box α r d 0 := by
  have hh : (t/2).im + (t/2).im = t.im := by
    rw [← Complex.add_im, add_halves]
  simp only [box, Set.mem_setOf_eq, Complex.add_im, Complex.sub_im, one_mul] at hy ⊢
  obtain ⟨hr, hd⟩ := hy
  refine ⟨⟨?_, hd⟩, ⟨?_, hd⟩, ⟨?_, hd⟩, ⟨?_, hd⟩, ⟨?_, hd⟩⟩
  all_goals
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;>
      linarith only [hr, hh, le_abs_self y.im, neg_le_abs y.im,
        le_abs_self t.im, neg_le_abs t.im, abs_nonneg t.im]

end Tilt

end TwistBand
