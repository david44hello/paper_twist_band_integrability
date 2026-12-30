-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.Extremal


-- The normalized denominators attain a maximum on every tail.
private theorem tail_record (q : ℕ → ℕ) (qpos : ∀ j, 0 < q j)
    {A B : ℝ} (hB : Real.exp A < B)
    (hg : ∀ᶠ j in Filter.atTop, (q j : ℝ) ≤ Real.exp (A * j))
    (L : ℕ) :
    ∃ k : ℕ, L ≤ k ∧
      ∀ d : ℕ, (q (k + d) : ℝ) ≤ (q k : ℝ) * B ^ d := by
  have hB0 : 0 < B := lt_trans (Real.exp_pos A) hB
  let u : ℕ → ℝ := fun j => (q j : ℝ) / B ^ j
  have hqL : 0 < (q L : ℝ) := by exact_mod_cast qpos L
  have huL : 0 < u L := div_pos hqL (pow_pos hB0 L)
  have hρ0 : 0 ≤ Real.exp A / B :=
    (div_pos (Real.exp_pos A) hB0).le
  have hρ1 : Real.exp A / B < 1 := (div_lt_one hB0).2 hB
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one huL hρ1
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hg
  -- Beyond both cutoffs the geometric majorant is smaller than u L.
  let s := Finset.Icc L (L + J + M)
  have hLs : L ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s u ⟨L, hLs⟩
  have hLk : L ≤ k := (Finset.mem_Icc.mp hk).1
  have htail (j : ℕ) (hj : L ≤ j) : u j ≤ u k := by
    by_cases h : j ≤ L + J + M
    · exact hmax j (Finset.mem_Icc.mpr ⟨hj, h⟩)
    · have hjq : (q j : ℝ) ≤ Real.exp A ^ j := by
        rw [← Real.exp_nat_mul, mul_comm (j : ℝ) A]
        exact hJ j (by omega)
      calc
        u j ≤ Real.exp A ^ j / B ^ j :=
          div_le_div_of_nonneg_right hjq (pow_pos hB0 j).le
        _ = (Real.exp A / B) ^ j := (div_pow _ _ _).symm
        _ ≤ (Real.exp A / B) ^ M :=
          pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
        _ ≤ u L := hM.le
        _ ≤ u k := hmax L hLs
  refine ⟨k, hLk, ?_⟩
  intro d
  have hd := htail (k + d) (by omega)
  change (q (k + d) : ℝ) / B ^ (k + d) ≤
    (q k : ℝ) / B ^ k at hd
  calc
    (q (k + d) : ℝ) ≤ (q k : ℝ) / B ^ k * B ^ (k + d) :=
      (div_le_iff₀ (pow_pos hB0 (k + d))).mp hd
    _ = (q k : ℝ) * B ^ d := by
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hB0 k).ne']

-- Iteration of the two-step doubling inequality.
private theorem even_lower_bound (q : ℕ → ℕ)
    (qdbl : ∀ j, 2 * q j ≤ q (j + 2)) (k t : ℕ) :
    2 ^ t * q k ≤ q (k + 2 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc,
      show k + 2 * (t + 1) = k + 2 * t + 2 by omega]
    exact (Nat.mul_le_mul_left 2 ih).trans (qdbl (k + 2 * t))

-- If all earlier offsets miss the threshold, the exponential cost of
-- reaching offset d is bounded by a fixed power of 1 + n / q k.
private theorem offset_power (q : ℕ → ℕ)
    (qpos : ∀ j, 0 < q j)
    (qdbl : ∀ j, 2 * q j ≤ q (j + 2))
    (k n d r : ℕ)
    (hmin : ∀ i : ℕ, i < d → q (k + i) < 2 * n) :
    ((2 : ℝ) ^ r) ^ d ≤
      (4 : ℝ) ^ (2 * r) *
        (1 + (n : ℝ) / (q k : ℝ)) ^ (2 * r) := by
  let t := (d - 1) / 2
  have hlen : d ≤ 2 * (t + 1) := by
    unfold t
    omega
  -- For d > 0, the even offset 2*t is strictly earlier than d.
  -- The extra q k on the right also covers d = 0.
  have hnat : 2 ^ (t + 1) * q k ≤ 4 * (q k + n) := by
    rw [pow_succ', mul_assoc]
    by_cases hd : d = 0
    · have ht : t = 0 := by simp [t, hd]
      rw [ht, pow_zero, one_mul]
      omega
    · have hi : 2 * t < d := by
        unfold t
        omega
      have hlt : 2 ^ t * q k < 2 * n :=
        lt_of_le_of_lt (even_lower_bound q qdbl k t) (hmin (2 * t) hi)
      omega
  have hQ : 0 < (q k : ℝ) := by exact_mod_cast qpos k
  have hscale : (2 : ℝ) ^ (t + 1) ≤
      4 * (1 + (n : ℝ) / (q k : ℝ)) := by
    rw [← div_self hQ.ne', ← add_div, ← mul_div_assoc, le_div_iff₀ hQ]
    exact_mod_cast hnat
  have hdeg : r * d ≤ (t + 1) * (2 * r) := by
    calc
      r * d ≤ r * (2 * (t + 1)) := Nat.mul_le_mul_left r hlen
      _ = (t + 1) * (2 * r) := by ring
  calc
    ((2 : ℝ) ^ r) ^ d = (2 : ℝ) ^ (r * d) :=
      (pow_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ ((t + 1) * (2 * r)) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg
    _ = ((2 : ℝ) ^ (t + 1)) ^ (2 * r) := pow_mul _ _ _
    _ ≤ (4 * (1 + (n : ℝ) / (q k : ℝ))) ^ (2 * r) :=
      pow_le_pow_left₀ (by positivity) hscale _
    _ = (4 : ℝ) ^ (2 * r) *
        (1 + (n : ℝ) / (q k : ℝ)) ^ (2 * r) :=
      mul_pow _ _ _

theorem scales_of_growth (α : ℝ) (q : ℕ → ℕ)
    (qpos : ∀ j, 0 < q j)
    (qdbl : ∀ j, 2 * q j ≤ q (j + 2))
    (best : ∀ j n : ℕ, 0 < n → 2 * n ≤ q j → ∀ z : ℤ,
      period / (2 * (q j : ℝ)) ≤ |(n : ℝ) * α - (z : ℝ) * period|)
    (growth : ∃ A : ℝ, ∀ᶠ j in Filter.atTop,
      (q j : ℝ) ≤ Real.exp (A * j)) :
    Admissible α := by
  obtain ⟨A, hA⟩ := growth
  -- Choose a positive integer r with exp A < 2^r.
  obtain ⟨r, hr⟩ := exists_nat_gt (Real.exp A)
  have hrpos : 0 < r := by
    exact_mod_cast (Real.exp_pos A).trans hr
  have hB : Real.exp A < (2 : ℝ) ^ r := by
    refine lt_trans hr ?_
    exact_mod_cast r.lt_two_pow_self
  have hp : 0 < period := by
    unfold period
    exact mul_pos (by norm_num) Real.pi_pos
  -- Every sufficiently late index has a large denominator, even
  -- without a hypothesis relating immediately consecutive indices.
  have hlarge (k t : ℕ) : t < q (k + 2 * t) := by
    calc
      t < 2 ^ t := t.lt_two_pow_self
      _ ≤ 2 ^ t * q k := Nat.le_mul_of_pos_right _ (qpos k)
      _ ≤ q (k + 2 * t) := even_lower_bound q qdbl k t
  refine ⟨period / (2 * (4 : ℝ) ^ (2 * r)), ((2 * r : ℕ) : ℝ),
    div_pos hp (by positivity), ?_, ?_⟩
  · exact_mod_cast (show 2 ≤ 2 * r by omega)
  intro N
  obtain ⟨k, hk, hrec⟩ := tail_record q qpos hB hA (2 * N)
  have hkN := hlarge (k - 2 * N) N
  rw [Nat.sub_add_cancel hk] at hkN
  refine ⟨q k, hkN, ?_⟩
  intro n hn z
  -- Take m = k + d, where d is the first offset reaching 2*n.
  have hex : ∃ d : ℕ, 2 * n ≤ q (k + d) :=
    ⟨2 * (2 * n), (hlarge k (2 * n)).le⟩
  let d := Nat.find hex
  have hd : 2 * n ≤ q (k + d) := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < d) : q (k + i) < 2 * n :=
    lt_of_not_ge (Nat.find_min hex hi)
  have hqk : 0 < (q k : ℝ) := by exact_mod_cast qpos k
  have hqm : 0 < (q (k + d) : ℝ) := by
    exact_mod_cast qpos (k + d)
  have hupper : (q (k + d) : ℝ) ≤
      (q k : ℝ) * ((4 : ℝ) ^ (2 * r) *
        (1 + (n : ℝ) / (q k : ℝ)) ^ (2 * r)) :=
    (hrec d).trans
      (mul_le_mul_of_nonneg_left
        (offset_power q qpos qdbl k n d r hmin) hqk.le)
  refine le_trans ?_ (best (k + d) n hn hd z)
  rw [Real.rpow_natCast, div_div]
  apply div_le_div_of_nonneg_left hp.le
    (mul_pos (by norm_num : (0 : ℝ) < 2) hqm)
  calc
    2 * (q (k + d) : ℝ) ≤
        2 * ((q k : ℝ) * ((4 : ℝ) ^ (2 * r) *
          (1 + (n : ℝ) / (q k : ℝ)) ^ (2 * r))) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = (2 * (4 : ℝ) ^ (2 * r)) *
        ((q k : ℝ) * (1 + (n : ℝ) / (q k : ℝ)) ^ (2 * r)) := by
      ring

end TwistBand.Extremal
