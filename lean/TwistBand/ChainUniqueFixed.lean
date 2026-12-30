-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}
theorem unique_fixed {U : Set ℂ} {T : ℂ → Vec → Vec} (h : MapData q r U T)
    (hl : LipschitzHalf q r U T) {y : ℂ} (hy : y ∈ U)
    (hD : fixed q D) (hG : fixed q G) (hd : size q D r) (hg : size q G r)
    (htd : T y D = D) (htg : T y G = G) : D = G := by
  have hr : 0 < r := h.radius
  have h₀ : size q (D - G) (2 * r) := by
    rw [sub_eq_add_neg, two_mul]
    exact size.plus hd (size.neg hg) hr.le hr.le
  let R : ℕ → ℝ := fun n => 2 * r * (1 / 2 : ℝ) ^ n
  have hR (n : ℕ) : R (n + 1) = R n / 2 := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hb (n : ℕ) : 0 < R n ∧ R n ≤ 2 * r ∧ size q (D - G) (R n) := by
    induction n with
    | zero =>
      rw [show R 0 = 2 * r by simp [R]]
      exact ⟨by positivity, le_rfl, h₀⟩
    | succ n ih =>
      obtain ⟨hp, hu, hs⟩ := ih
      have hh := hl y hy D G hD hG hd hg (R n) hp hu hs
      rw [htd, htg] at hh
      rw [hR n]
      exact ⟨by linarith only [hp], by linarith only [hp, hu], hh⟩
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (q : ℝ) * R n) atTop (𝓝 0) := by
    simpa only [R, mul_zero] using (hpow.const_mul (2 * r)).const_mul (q : ℝ)
  funext j
  by_cases hj : j < q
  · have hle : ‖(D - G) j‖ ≤ 0 := by
      apply ge_of_tendsto hlim
      exact Eventually.of_forall fun n =>
        (size_bound (hb n).1.le (hb n).2.2).2 j hj
    apply sub_eq_zero.mp
    change (D - G) j = 0
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · have hj' : q ≤ j := Nat.le_of_not_lt hj
    rw [hD.2 j hj', hG.2 j hj']

end Chain

end TwistBand
