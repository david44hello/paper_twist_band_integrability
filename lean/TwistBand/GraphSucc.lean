-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SpeedBound

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem successor_slopes {F : Plane → Plane} {γ V : ℝ → ℝ} {α : ℝ}
    (hv : BaseConjugacy (successor F γ) α V) :
    BoundedSlopes (successor F γ) := by
  obtain ⟨_, ⟨m, M, hm, hM, hs⟩, hsurj, hconj⟩ := hv
  have hmono : StrictMono V := by
    intro u v huv
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr huv)).trans_le (hs u v huv.le).1)
  refine ⟨m / M, M / m, div_pos hm hM, div_pos hM hm, ?_⟩
  intro x y hxy
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  have huv : u ≤ v := hmono.le_iff_le.mp hxy
  obtain ⟨hl, hu⟩ := hs u v huv
  have hshift := hs (u + α) (v + α) (by linarith)
  have heq : v + α - (u + α) = v - u := by ring
  rw [heq] at hshift
  rw [hconj u, hconj v]
  constructor
  · refine le_trans ?_ hshift.1
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc
      m * (V v - V u) ≤ m * (M * (v - u)) :=
        mul_le_mul_of_nonneg_left hu hm.le
      _ = m * (v - u) * M := by ring
  · refine le_trans hshift.2 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    calc
      M * (v - u) * m = M * (m * (v - u)) := by ring
      _ ≤ M * (V v - V u) := mul_le_mul_of_nonneg_left hl hM.le

theorem successor_positive {f : ℝ → ℝ} (h : BoundedSlopes f) (hd : ContDiff ℝ 1 f) :
    ∀ x, 0 < deriv f x := by
  obtain ⟨m, M, hm, _, hs⟩ := h
  intro x
  have hx : DifferentiableAt ℝ f x := hd.differentiable (by simp) x
  have hsub : Ioi x ⊆ {x}ᶜ := by
    intro y hy
    exact ne_of_gt (show x < y from hy)
  have ht : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hx.hasDerivAt).mono_left
      (nhdsWithin_mono x hsub)
  refine hm.trans_le (ge_of_tendsto ht ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hxy : x < y := hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)]
  exact (hs x y hxy.le).1

end TwistBand
