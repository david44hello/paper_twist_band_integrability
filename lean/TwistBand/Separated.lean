-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Grid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Divisors

theorem separation_grid {α c τ : ℝ} {Q : ℕ} (hc : 0 < c) (ht : 2 ≤ τ) (hQ : 0 < Q)
    (h : test α c τ Q) (k : ℕ) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ n.natAbs ≤ (k+1)*Q) :
    let d := c / ((Q : ℝ)*(3*((k:ℝ)+1)) ^ τ)
    (∀ i ∈ s, d ≤ |phase α i|) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |phase α i - phase α j|) := by
  intro d
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hk : 0 ≤ (k : ℝ) := by positivity
  have htau : 0 ≤ τ := by linarith
  have hbound (n : ℕ) (hn : 0 < n) (hnle : n ≤ 2 * ((k+1)*Q)) (z : ℤ) :
      d ≤ |(n : ℝ)*α - (z : ℝ)*period| := by
    have hnr : (n : ℝ) ≤ 2 * (((k : ℝ) + 1) * (Q : ℝ)) := by
      exact_mod_cast hnle
    have hdiv : (n : ℝ) / Q ≤ 2 * ((k : ℝ) + 1) := by
      apply (div_le_iff₀ hQr).2
      rw [mul_assoc]
      exact hnr
    have hbase : 1 + (n : ℝ) / Q ≤ 3 * ((k : ℝ) + 1) := by
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hbase htau
    refine le_trans ?_ (h n hn z)
    unfold d
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (mul_le_mul_of_nonneg_left hpow hQr.le)
  have hordered (i j : ℤ) (hi : i.natAbs ≤ (k+1)*Q)
      (hj : j.natAbs ≤ (k+1)*Q) (hij : j < i) :
      d ≤ |phase α i - phase α j| := by
    have hdiff : 0 < i - j := sub_pos.mpr hij
    have hn : 0 < (i-j).natAbs := Int.natAbs_pos.mpr hdiff.ne'
    have hnle : (i-j).natAbs ≤ 2 * ((k+1)*Q) := by
      calc
        (i-j).natAbs ≤ i.natAbs + j.natAbs := by
          simpa only [sub_eq_add_neg, Int.natAbs_neg] using
            Int.natAbs_add_le i (-j)
        _ ≤ (k+1)*Q + (k+1)*Q := Nat.add_le_add hi hj
        _ = 2 * ((k+1)*Q) := (two_mul _).symm
    have hcast : ((i-j).natAbs : ℝ) = (i : ℝ) - (j : ℝ) := by
      have he : ((i-j).natAbs : ℤ) = i-j :=
        Int.natAbs_of_nonneg hdiff.le
      simpa only [Int.cast_natCast, Int.cast_sub] using
        congrArg (fun z : ℤ => (z : ℝ)) he
    refine le_of_le_of_eq (hbound (i-j).natAbs hn hnle
      (round ((i : ℝ)*α / period) - round ((j : ℝ)*α / period))) ?_
    unfold phase
    rw [hcast, Int.cast_sub]
    congr 1
    ring
  have hsep (i j : ℤ) (hi : i.natAbs ≤ (k+1)*Q)
      (hj : j.natAbs ≤ (k+1)*Q) (hne : i ≠ j) :
      d ≤ |phase α i - phase α j| := by
    rcases lt_or_gt_of_ne hne with hij | hij
    · rw [abs_sub_comm]
      exact hordered j i hj hi hij
    · exact hordered i j hi hj hij
  constructor
  · intro i hi
    have hz : phase α 0 = 0 := by simp [phase]
    simpa only [hz, sub_zero] using
      hsep i 0 (hs i hi).2 (by simp) (hs i hi).1
  · intro i hi j hj hij
    exact hsep i j (hs i hi).2 (hs j hj).2 hij

end TwistBand
