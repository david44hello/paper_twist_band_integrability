-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Control

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Cutoff Spectral
theorem pass_to_width (s r M : ℝ) (hs : 0 < s) (hr : s < r) (E : ℂ → ℂ)
    (hh : ∀ d : ℝ, s < d → d < r → ∀ z ∈ strip s, ‖E z - partialPoly E s z‖ ≤
      2*M*Real.exp (-(d-s)*(16/s)) / (1-Real.exp (-(d-s)))) :
    ∀ z ∈ strip s, ‖E z - partialPoly E s z‖ ≤
      2*M*Real.exp (-(r-s)*(16/s)) / (1-Real.exp (-(r-s))) := by
  let f : ℝ → ℝ := fun d =>
    2*M*Real.exp (-(d-s)*(16/s)) / (1-Real.exp (-(d-s)))
  have hden : 1 - Real.exp (-(r-s)) ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    linarith
  have hcont : ContinuousAt f r := by
    unfold f
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact hden
  have hlim : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hgt : ∀ᶠ d : ℝ in 𝓝[<] r, s < d :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)
  have hlt : ∀ᶠ d : ℝ in 𝓝[<] r, d < r :=
    self_mem_nhdsWithin
  intro z hz
  have hbound : ∀ᶠ d : ℝ in 𝓝[<] r, ‖E z - partialPoly E s z‖ ≤ f d := by
    filter_upwards [hgt, hlt] with d hsd hdr
    exact hh d hsd hdr z hz
  exact ge_of_tendsto hlim hbound

end TwistBand
