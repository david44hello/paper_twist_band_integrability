-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Region
public import TwistBand.TwistOrder

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Region

private theorem area_lift_nat (V : ℝ → ℝ) (h : Lift V) (x : ℝ) (n : ℕ) :
    V (x + (n : ℝ) * period) = V x + (n : ℝ) * period := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      h (x + (n : ℝ) * period), ih, add_assoc]

theorem area_limit (H : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (M : ℝ) (hm : 0 < M) (hl : Lift f) (hH : ∀ j, Lift (H j))
    (hLip : ∀ j x y, x ≤ y → 0 ≤ H j y - H j x ∧ H j y - H j x ≤ M*(y-x))
    (hg : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x)))
    (hb : ∀ j x y, x ≤ y → H j y - H j x ≤ H j (hi f (g j) y) - H j (lo f (g j) x)) :
    ∀ x y, x ≤ y → Tendsto
      (fun j => H j (f y) - H j (f x) - (H j y - H j x)) atTop (𝓝 0) := by
  have lower (j : ℕ) (a b : ℝ) (hab : a ≤ b) :
      -(M * (|g j b - f b| + |g j a - f a|)) ≤
        H j (f b) - H j (f a) - (H j b - H j a) := by
    have hhi : hi f (g j) b - f b ≤ |g j b - f b| := by
      unfold hi
      rcases le_total (f b) (g j b) with h | h
      · rw [max_eq_right h]
        exact le_abs_self _
      · rw [max_eq_left h, sub_self]
        exact abs_nonneg _
    have hlo : f a - lo f (g j) a ≤ |g j a - f a| := by
      unfold lo
      rcases le_total (f a) (g j a) with h | h
      · rw [min_eq_left h, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right h, abs_sub_comm (g j a) (f a)]
        exact le_abs_self _
    have hr : H j (hi f (g j) b) - H j (f b) ≤ M * |g j b - f b| :=
      (hLip j (f b) (hi f (g j) b) (le_max_left _ _)).2.trans
        (mul_le_mul_of_nonneg_left hhi hm.le)
    have hlft : H j (f a) - H j (lo f (g j) a) ≤ M * |g j a - f a| :=
      (hLip j (lo f (g j) a) (f a) (min_le_left _ _)).2.trans
        (mul_le_mul_of_nonneg_left hlo hm.le)
    linarith only [hb j a b hab, hr, hlft]
  have herr (a b : ℝ) :
      Tendsto (fun j => M * (|g j b - f b| + |g j a - f a|))
        atTop (𝓝 0) := by
    have hzero (u : ℝ) :
        Tendsto (fun j => |g j u - f u|) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => f u) atTop (𝓝 (f u)) :=
        tendsto_const_nhds
      simpa only [sub_self, abs_zero] using ((hg u).sub hc).abs
    have hcM : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) :=
      tendsto_const_nhds
    simpa only [add_zero, mul_zero] using
      hcM.mul ((hzero b).add (hzero a))
  intro x y hxy
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((y - x) / period)
  let z := x + (k : ℝ) * period
  have hyz : y ≤ z := by
    dsimp [z]
    linarith only [(div_lt_iff₀ hp).mp hk]
  have hneg :
      Tendsto (fun j => -(M * (|g j y - f y| + |g j x - f x|)))
        atTop (𝓝 0) := by
    simpa only [neg_zero] using (herr x y).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg (herr y z) ?_ ?_
  · intro j
    exact lower j x y hxy
  · intro j
    have hHz : H j z = H j x + (k : ℝ) * period :=
      area_lift_nat (H j) (hH j) x k
    have hfz : f z = f x + (k : ℝ) * period :=
      area_lift_nat f hl x k
    have hHfz : H j (f z) = H j (f x) + (k : ℝ) * period := by
      rw [hfz]
      exact area_lift_nat (H j) (hH j) (f x) k
    change H j (f y) - H j (f x) - (H j y - H j x) ≤
      M * (|g j z - f z| + |g j y - f y|)
    linarith only [lower j y z hyz, hHz, hHfz]

end TwistBand
