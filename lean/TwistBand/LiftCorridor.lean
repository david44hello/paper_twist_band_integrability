-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Row Cutoff

theorem scale_selection {A R T : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (ha : Tendsto (fun s => A s / s^4) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto (fun s => R s / s^3) (𝓝[>] 0) (𝓝 0))
    (ht : Tendsto (fun s => T s / s^3) (𝓝[>] 0) (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (2*C + 2/period)*A s ≤ (ε*s^2)^2 ∧
        C * R s + (1+C)*T s ≤ ε*s^3 := by
  have hA : Tendsto (fun s => (2*C + 2/period) * (A s / s^4))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (2*C + 2/period)
  have hRT : Tendsto (fun s => C * (R s / s^3) + (1+C) * (T s / s^3))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hr.const_mul C).add (ht.const_mul (1+C))
  have h₁ : ∀ᶠ s in 𝓝[>] (0:ℝ),
      (2*C + 2/period) * (A s / s^4) < ε^2 :=
    hA.eventually (Iio_mem_nhds (pow_pos he 2))
  have h₂ : ∀ᶠ s in 𝓝[>] (0:ℝ),
      C * (R s / s^3) + (1+C) * (T s / s^3) < ε :=
    hRT.eventually (Iio_mem_nhds he)
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s :=
    self_mem_nhdsWithin
  filter_upwards [hpos, h₁, h₂] with s hs hAs hRTs
  constructor
  · rw [← mul_div_assoc] at hAs
    calc
      (2*C + 2/period)*A s ≤ ε^2 * s^4 :=
        ((div_lt_iff₀ (pow_pos hs 4)).mp hAs).le
      _ = (ε*s^2)^2 := by ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] at hRTs
    exact ((div_lt_iff₀ (pow_pos hs 3)).mp hRTs).le

end TwistBand
