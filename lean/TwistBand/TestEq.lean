-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem local_equations {R : Fn} (hh : DifferentiableAt ℂ H t) (hg : DifferentiableAt ℂ G t)
    (hx : DifferentiableAt ℂ X t) (hy : DifferentiableAt ℂ Y t)
    (h0 : E t = 0) (hz : m n t = 0 → HasDerivAt E 0 t)
    (h1 : ∀ᶠ z in 𝓝 t, delta (-n) z * H z = R z - I)
    (h2 : ∀ᶠ z in 𝓝 t, E z = m n z * (G z + X z) + R z + Y z) :
    Equations t n I H G X Y E := by
  refine ⟨hh, hg, hx, hy, h0, hz, ?_⟩
  filter_upwards [h1, h2] with z h1z h2z
  have hw : wave ((-n : ℤ) : ℝ) z = wave n (-z) := by
    simp only [wave, Int.cast_neg, Complex.ofReal_neg, mul_neg, neg_mul]
  have hd : delta (-n) z = -m n z := by
    unfold delta m
    rw [hw, neg_sub]
  rw [hd] at h1z
  rw [h2z, sub_eq_iff_eq_add.mp h1z.symm]
  ring

end Testing

end TwistBand
