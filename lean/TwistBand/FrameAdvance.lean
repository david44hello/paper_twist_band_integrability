-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.JacAnalytic

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

theorem frame_advance {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (hg : InvariantGraph F γ) (hv : BaseConjugacy (successor F γ) α V)
    (hp : PositiveSpeed V) : advances F γ V α := by
  have hF (x : ℝ) : F (point γ V x) = point γ V (x + α) := by
    apply Prod.ext
    · exact hv.2.2.2 x
    · exact (hg.2.2 (V x)).trans (congrArg γ (hv.2.2.2 x))
  intro h y
  have hs : speed V y ≠ 0 := (hp.2 y).ne'
  have hsec : point γ V y + frame γ V y (u V h y) (v γ V h y) =
      point γ V (y + h) := by
    apply Prod.ext
    · change V y + speed V y * u V h y = V (y + h)
      unfold u
      field_simp [hs] <;> ring
    · change γ (V y) + (speed V y * slope γ V y * u V h y +
          v γ V h y / speed V y) = γ (V (y + h))
      unfold u v
      field_simp [hs] <;> ring
  rw [step, hsec, hF (y + h), hF y, add_right_comm y h α] <;> rfl

end TwistBand
