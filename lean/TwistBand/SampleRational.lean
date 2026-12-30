-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.EnvelopeLocal
public import TwistBand.EnvelopeRows
public import TwistBand.RowTranslate
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss

private def residue (q : ℕ) (a : ℤ) (j : ℕ) : ℕ :=
  ((j : ℤ) * a % (q : ℤ)).toNat

private lemma residue_spec {q : ℕ} (hq : 0 < q) (a : ℤ) (j : ℕ) :
    residue q a j ∈ Finset.range q ∧
      ∃ m : ℤ, (j : ℤ) * a = (residue q a j : ℤ) + (q : ℤ) * m := by
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hn := Int.emod_nonneg ((j : ℤ) * a) hq'.ne'
  have hl := Int.emod_lt_of_pos ((j : ℤ) * a) hq'
  have hr : (residue q a j : ℤ) = (j : ℤ) * a % (q : ℤ) :=
    Int.toNat_of_nonneg hn
  constructor
  · rw [Finset.mem_range]
    omega
  · refine ⟨(j : ℤ) * a / (q : ℤ), ?_⟩
    rw [hr, Int.emod_def] <;> ring

private lemma residue_unique {q j k : ℕ}
    (hj : j ∈ Finset.range q) (hk : k ∈ Finset.range q)
    (m : ℤ) (h : (j : ℤ) = (k : ℤ) + (q : ℤ) * m) :
    k = j := by
  rw [Finset.mem_range] at hj hk
  have hq : (0 : ℤ) ≤ (q : ℤ) := by omega
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hneg := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hq
    rw [mul_neg_one] at hneg
    omega
  · rw [hm, mul_zero, add_zero] at h
    omega
  · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hq
    rw [mul_one] at hpos
    omega

private lemma residue_inverse {q : ℕ} (hq : 0 < q) {a b c : ℤ}
    (h : b * a + c * (q : ℤ) = 1)
    {j : ℕ} (hj : j ∈ Finset.range q) :
    residue q b (residue q a j) = j := by
  obtain ⟨m, hm⟩ := (residue_spec hq a j).2
  obtain ⟨hk, n, hn⟩ := residue_spec hq b (residue q a j)
  apply residue_unique hj hk (n + m * b + (j : ℤ) * c)
  linear_combination b * hm + hn - (j : ℤ) * h

private lemma residue_periodic {q : ℕ} (hq : 0 < q) (i : ℤ)
    {f : ℝ → ℝ} (hp : Function.Periodic f period) (x : ℝ) (j : ℕ) :
    f (x + j * Disk.center q i) =
      f (x + (residue q i j : ℝ) * (period / q)) := by
  obtain ⟨m, hm⟩ := (residue_spec hq i j).2
  have hm' : (j : ℝ) * (i : ℝ) =
      (residue q i j : ℝ) + (q : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hper : (q : ℝ) * (m : ℝ) * (period / (q : ℝ)) =
      m • period := by
    rw [zsmul_eq_mul, mul_comm (q : ℝ) (m : ℝ), mul_assoc,
      mul_comm (q : ℝ) (period / (q : ℝ)), div_mul_cancel₀ _ hq']
  calc
    f (x + j * Disk.center q i) =
        f (x + ((j : ℝ) * (i : ℝ)) * (period / (q : ℝ))) := by
          congr 1
          simp only [Disk.center, Int.cast_natCast, div_eq_mul_inv]
          ring
    _ = f (x + (residue q i j : ℝ) * (period / q) + m • period) := by
          rw [hm', add_mul, ← add_assoc, hper]
    _ = f (x + (residue q i j : ℝ) * (period / q)) :=
          hp.zsmul m _

theorem primitive_sum {q : ℕ} {i : ℤ} (hq : 0 < q) (hi : IsCoprime i (q:ℤ))
    {f : ℝ → ℝ} (hp : Function.Periodic f period) (x : ℝ) :
    ∑ j ∈ Finset.range q, f (x+j*Disk.center q i) =
    ∑ j ∈ Finset.range q, f (x+j*(period/q)) := by
  obtain ⟨b, c, h⟩ := hi
  have h' : i * b + c * (q : ℤ) = 1 := by
    rw [mul_comm i b]
    exact h
  refine Finset.sum_bij (fun j _ => residue q i j) ?_ ?_ ?_ ?_
  · intro j _
    exact (residue_spec hq i j).1
  · intro j hj k hk he
    calc
      j = residue q b (residue q i j) := (residue_inverse hq h hj).symm
      _ = residue q b (residue q i k) := congrArg (residue q b) he
      _ = k := residue_inverse hq h hk
  · intro j hj
    exact ⟨residue q b j, (residue_spec hq b j).1,
      residue_inverse hq h' hj⟩
  · intro j _
    exact residue_periodic hq i hp x j

end Sample

end TwistBand
