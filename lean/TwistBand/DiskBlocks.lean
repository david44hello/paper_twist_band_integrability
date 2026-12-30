-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.DiskGrid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors Spectral

private lemma cluster_constraints {Q : ℕ} (hq : 0 < Q) (n : ℤ) :
    (Q : ℤ) * cluster Q n ≤ 4*n ∧
    4*n < (Q : ℤ) * cluster Q n + (Q : ℤ) := by
  have hQ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hq
  have hlo := Int.emod_nonneg (4*n) hQ.ne'
  have hhi := Int.emod_lt_of_pos (4*n) hQ
  rw [Int.emod_def] at hlo hhi
  unfold cluster
  constructor <;> linarith only [hlo, hhi]

private lemma cluster_mem_Icc {K Q : ℕ} (hq : 0 < Q) {n : ℤ}
    (hn : retained K Q n) :
    cluster Q n ∈ Finset.Icc (-(8 * (K : ℤ))) (8 * (K : ℤ)) := by
  have hQ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hq
  have hsize : (n.natAbs : ℤ) ≤ 2 * (K : ℤ) * (Q : ℤ) := by
    exact_mod_cast hn.2
  have hmin : -(2 * (K : ℤ) * (Q : ℤ)) ≤ n := by omega
  have hmax : n ≤ 2 * (K : ℤ) * (Q : ℤ) := by omega
  obtain ⟨hl, hu⟩ := cluster_constraints hq n
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! h
    have hs : cluster Q n + 1 ≤ -(8 * (K : ℤ)) := by omega
    have ht := mul_le_mul_of_nonneg_left hs hQ.le
    linarith only [ht, hu, hmin]
  · by_contra! h
    have ht := mul_lt_mul_of_pos_left h hQ
    linarith only [ht, hl, hmax]

theorem blocks {K Q : ℕ} (hq : 0 < Q) (J : Finset ℤ)
    (hr : ∀ n ∈ J, retained K Q n) :
    (J.image (cluster Q)).card ≤ 16*K+1 ∧
    ∀ n ∈ J, ∀ m ∈ J, cluster Q n = cluster Q m → 4*(n-m).natAbs ≤ Q := by
  constructor
  · have hsub : J.image (cluster Q) ⊆
        Finset.Icc (-(8 * (K : ℤ))) (8 * (K : ℤ)) := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact cluster_mem_Icc hq (hr n hn)
    apply (Finset.card_le_card hsub).trans
    rw [Int.card_Icc]
    omega
  · intro n _ m _ h
    have hn := cluster_constraints hq n
    have hm := cluster_constraints hq m
    rw [h] at hn
    omega

end Disk

end TwistBand
