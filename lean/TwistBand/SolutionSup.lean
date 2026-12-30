-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Spectral

theorem analytic_uniform_bound {r : ℝ} (hr : 0 < r) {f : Fn} (hf : StripFunction r f) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ strip r, ‖f z‖ ≤ M := by
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let K : Set ℂ := g '' (Icc (0 : ℝ) period ×ˢ Icc (-r) r)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hK : IsCompact K := by
    exact (isCompact_Icc.prod isCompact_Icc).image hg
  have hsub : K ⊆ strip r := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hy : -r ≤ y ∧ y ≤ r := hxy.2
    simpa [strip, g, Complex.mul_im] using (abs_le.mpr hy)
  have hcont : ContinuousOn f K := by
    intro z hz
    exact (hf.1 z (hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max C r, hr.trans_le (le_max_right C r), ?_⟩
  intro z hz
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  let k : ℤ := ⌊z.re / period⌋
  have hk : (k : ℝ) * period ≤ z.re := by
    exact (le_div_iff₀ hp).mp (Int.floor_le (z.re / period))
  have hk' : z.re < ((k : ℝ) + 1) * period := by
    exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (z.re / period))
  let t : ℝ := (k : ℝ) * period
  have hx : z.re - t ∈ Icc (0 : ℝ) period := by
    unfold t
    exact ⟨sub_nonneg.mpr hk, by linarith⟩
  have hy : z.im ∈ Icc (-r) r :=
    abs_le.mp (show |z.im| ≤ r from hz)
  have hmem : z - (t : ℂ) ∈ K := by
    refine ⟨(z.re - t, z.im), ⟨hx, hy⟩, ?_⟩
    apply Complex.ext <;> simp [g, Complex.mul_re, Complex.mul_im]
  have hper : Function.Periodic f (t : ℂ) := by
    simpa [t, zsmul_eq_mul] using hf.2.1.zsmul k
  have heq : f z = f (z - (t : ℂ)) := by
    simpa only [sub_add_cancel] using hper (z - (t : ℂ))
  rw [heq]
  exact (hC _ hmem).trans (le_max_left C r)

theorem solution_sup {α r B : ℝ} {f : Fn} (hb : 0 ≤ B) (h : l1control α f r B) :
    supBound (solution α f) r B := by
  intro z hz
  let a : ℤ → ℂ := fun n => term α f n z
  change ‖∑' n : ℤ, a n‖ ≤ B
  by_cases ha : Summable a
  · have ht : Tendsto (fun s : Finset ℤ => ∑ n ∈ s, a n)
        atTop (𝓝 (∑' n : ℤ, a n)) := ha.hasSum
    apply le_of_tendsto ht.norm
    exact Eventually.of_forall fun s =>
      (norm_sum_le s a).trans (h z hz s)
  · rw [tsum_eq_zero_of_not_summable ha, norm_zero]
    exact hb

end TwistBand
