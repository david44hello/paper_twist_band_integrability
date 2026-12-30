-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts
public import TwistBand.TiltUpdate

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem update_price (hP : 2 ≤ P) (hM : 1 ≤ M) (he : 0 < e)
    (hu : 0 ≤ u) (hδ : 0 < δ) (hd : δ⁻¹ ≤ P)
    (hx : 2*P*(u*e) ≤ 1) (hY : 2*M*P*u ≤ Y) (hz : error M P h u ≤ Y) :
    u*e ≤ δ/2 ∧ 2*M/δ*(u*e) ≤ Y*e ∧
    defectCost M δ e (u*e) (h*e^2) (u*e^2) ≤ Y*e^2 := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hP0 : 0 ≤ P := by linarith only [hP]
  have hue : 0 ≤ u*e := mul_nonneg hu he.le
  refine ⟨?_, ?_, ?_⟩
  · have hs : 2*δ⁻¹*(u*e) ≤ 2*P*(u*e) := by
      gcongr
    calc
      u*e = 2*δ⁻¹*(u*e)*(δ/2) := by
        field_simp [hδ.ne'] <;> ring
      _ ≤ 1*(δ/2) :=
        mul_le_mul_of_nonneg_right (hs.trans hx) (by positivity)
      _ = δ/2 := one_mul _
  · rw [div_eq_mul_inv]
    calc
      2*M*δ⁻¹*(u*e) ≤ 2*M*P*(u*e) := by gcongr
      _ = 2*M*P*u*e := by ring
      _ ≤ Y*e := mul_le_mul_of_nonneg_right hY he.le
  · unfold defectCost
    simp only [div_eq_mul_inv]
    calc
      _ ≤ 2*(h*e^2+2*M*(u*e^2)+e*P*(u*e)+
            4*(M*P)*(u*e)^2+8*(M^3*P)*(u*e)^2) := by
          gcongr
      _ = error M P h u * e^2 := by
          unfold error
          ring
      _ ≤ Y*e^2 := mul_le_mul_of_nonneg_right hz (sq_nonneg e)

end Tilt.Price

end TwistBand
