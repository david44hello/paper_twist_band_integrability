-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Words

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
namespace CF

private theorem unitDet_appendDigit (v : Columns) (d : ℕ) (h : unitDet v) :
    unitDet (appendDigit v d) := by
  unfold unitDet at h ⊢
  have heq :
      ((appendDigit v d).p : ℤ) * (appendDigit v d).prevQ -
        ((appendDigit v d).prevP : ℤ) * (appendDigit v d).q =
      -((v.p : ℤ) * v.prevQ - (v.prevP : ℤ) * v.q) := by
    simp only [appendDigit, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring
  rw [heq, abs_neg]
  exact h

theorem word_arithmetic (j : ℕ) (d : Fin j → ℕ) :
    unitDet (prefixCols j d) ∧ (∏ i, (d i + 1)) ≤ wordDen j d ∧
    0 < wordDen j d := by
  unfold wordDen
  induction j with
  | zero =>
    norm_num [prefixCols, start, unitDet]
  | succ j ih =>
    let e : Fin j → ℕ := fun i => d i.castSucc
    let v := prefixCols j e
    let b := d (Fin.last j)
    obtain ⟨hdet, hprod, hpos⟩ := ih e
    rw [Fin.prod_univ_castSucc]
    change unitDet (appendDigit v b) ∧
      (∏ i, (e i + 1)) * (b + 1) ≤ (b + 1) * v.q + v.prevQ ∧
      0 < (b + 1) * v.q + v.prevQ
    refine ⟨unitDet_appendDigit v b hdet, ?_, ?_⟩
    · rw [Nat.mul_comm _ (b + 1)]
      exact le_trans (Nat.mul_le_mul_left (b + 1) hprod) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos b) hpos)
        (Nat.le_add_right _ _)

theorem cols_growth (a : ℕ → ℕ) (j : ℕ) :
    2 * (cols a j).q ≤ (cols a (j+2)).q := by
  rw [cols_succ a (j+1), cols_succ a j]
  simp only [appendDigit, add_mul, one_mul, two_mul]
  omega

theorem cols_coprime (v : Columns) (h : unitDet v) (k : ℤ) :
    IsCoprime ((v.p : ℤ) + k*v.q) (v.q : ℤ) := by
  unfold unitDet at h
  by_cases hd : 0 ≤ (v.p : ℤ) * v.prevQ - (v.prevP : ℤ) * v.q
  · rw [abs_of_nonneg hd] at h
    refine ⟨(v.prevQ : ℤ), -((v.prevP : ℤ) + k * v.prevQ), ?_⟩
    calc
      _ = (v.p : ℤ) * v.prevQ - (v.prevP : ℤ) * v.q := by ring
      _ = 1 := h
  · rw [abs_of_neg (lt_of_not_ge hd)] at h
    refine ⟨-(v.prevQ : ℤ), (v.prevP : ℤ) + k * v.prevQ, ?_⟩
    calc
      _ = -((v.p : ℤ) * v.prevQ - (v.prevP : ℤ) * v.q) := by ring
      _ = 1 := h

end CF

end TwistBand
