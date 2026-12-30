-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Words

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
namespace CF

private def cfTail (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => Int.fract (1 / cfTail x j)

private theorem irrational_fract_inv (y : ℝ) (hy : Irrational y) :
    Irrational (Int.fract (1 / y)) := by
  rintro ⟨r, hr⟩
  apply hy
  refine ⟨(r + (⌊1 / y⌋ : ℚ))⁻¹, ?_⟩
  rw [Rat.cast_inv, Rat.cast_add, Rat.cast_intCast, hr, Int.fract,
    sub_add_cancel, one_div, inv_inv]

private theorem cfTail_spec (x : ℝ) (hx : Irrational x)
    (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    Irrational (cfTail x j) ∧ 0 < cfTail x j ∧ cfTail x j < 1 := by
  induction j with
  | zero =>
      exact ⟨hx, hx0, hx1⟩
  | succ j ih =>
      rw [cfTail]
      have hi := irrational_fract_inv (cfTail x j) ih.1
      have hne : Int.fract (1 / cfTail x j) ≠ 0 := by
        intro h
        exact hi ⟨0, by rw [Rat.cast_zero, h]⟩
      exact ⟨hi, lt_of_le_of_ne (Int.fract_nonneg _) hne.symm,
        Int.fract_lt_one _⟩

private theorem cf_digit_step (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    y = 1 / ((((⌊1 / y⌋).toNat - 1 : ℕ) : ℝ) + 1 +
      Int.fract (1 / y)) := by
  have hf : (1 : ℤ) ≤ ⌊1 / y⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_one]
    exact (le_div_iff₀ hy0).2 (by simpa using hy1.le)
  have hd : (((⌊1 / y⌋).toNat - 1 : ℕ) : ℝ) + 1 = (⌊1 / y⌋ : ℝ) := by
    have h : (((⌊1 / y⌋).toNat - 1 : ℕ) : ℤ) + 1 = ⌊1 / y⌋ := by
      omega
    exact_mod_cast h
  rw [hd, Int.fract, add_comm (⌊1 / y⌋ : ℝ), sub_add_cancel]
  simp only [one_div, inv_inv]

private theorem eval_append_digit (v : Columns) (d : ℕ) (t : ℝ)
    (hq : 0 < v.q) (ht : 0 < t) :
    eval (appendDigit v d) t = eval v (1 / ((d : ℝ) + 1 + t)) := by
  have hq' : 0 < (v.q : ℝ) := by exact_mod_cast hq
  have hu : 0 < (d : ℝ) + 1 + t := by positivity
  have h₁ : 0 < ((d : ℝ) + 1) * v.q + v.prevQ + t * v.q := by
    positivity
  have h₂ : 0 < (v.q : ℝ) + 1 / ((d : ℝ) + 1 + t) * v.prevQ := by
    positivity
  simp only [eval, appendDigit, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  apply (div_eq_div_iff h₁.ne' h₂.ne').2
  field_simp <;> ring

theorem irrational_word (x : ℝ) (hx : Irrational x) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ a : ℕ → ℕ, ∀ j : ℕ, x ∈ cyl j (fun i => a i.val) := by
  let a : ℕ → ℕ := fun j => (⌊1 / cfTail x j⌋).toNat - 1
  have ht := cfTail_spec x hx hx0 hx1
  have hstep (j : ℕ) :
      cfTail x j = 1 / ((a j : ℝ) + 1 + cfTail x (j + 1)) := by
    exact cf_digit_step (cfTail x j) (ht j).2.1 (ht j).2.2
  have hrep (j : ℕ) :
      x = eval (cols a j) (cfTail x j) ∧ 0 < (cols a j).q := by
    induction j with
    | zero =>
        simp [cols_zero, start, eval, cfTail]
    | succ j ih =>
        rw [cols_succ]
        constructor
        · rw [eval_append_digit (cols a j) (a j) (cfTail x (j + 1))
            ih.2 (ht (j + 1)).2.1]
          exact ih.1.trans (congrArg (eval (cols a j)) (hstep j))
        · change 0 < (a j + 1) * (cols a j).q + (cols a j).prevQ
          have hq := ih.2
          positivity
  refine ⟨a, fun j => ?_⟩
  exact ⟨cfTail x j, ⟨(ht j).2.1.le, (ht j).2.2.le⟩, (hrep j).1.symm⟩

end CF

end TwistBand
