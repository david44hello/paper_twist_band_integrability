-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma signed_natAbs (i : ℤ) :
    (i.natAbs : ℤ) = i ∨ (i.natAbs : ℤ) = -i := by
  cases i with
  | ofNat k => exact Or.inl rfl
  | negSucc k => exact Or.inr rfl

private lemma resonant_integer {a : ℝ} (hm : m n a = 0) :
    ∃ z : ℤ, (n : ℝ) * a = (z : ℝ) * period := by
  have hz : Divisors.multiplier (-a) n = 0 := by
    unfold m at hm
    unfold Divisors.multiplier
    rw [Complex.ofReal_neg]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hm).symm
  have hb := multiplier_sine (-a) n
  rw [hz, norm_zero] at hb
  have hphase : Divisors.phase (-a) n = 0 := by
    by_contra hne
    exact (not_lt_of_ge hb) (mul_pos (by positivity) (abs_pos.mpr hne))
  unfold Divisors.phase at hphase
  refine ⟨-(round ((n : ℝ) * (-a) / period) : ℤ), ?_⟩
  rw [Int.cast_neg, neg_mul]
  linear_combination -hphase

private lemma resonant_integer_large (h : Scale α Q)
    {a : ℝ} (ht : |a-α| ≤ width Q) (hn : n ≠ 0)
    (hz : ∃ z : ℤ, (n : ℝ) * a = (z : ℝ) * period) :
    Q ≤ 4 * n.natAbs := by
  obtain ⟨p, hp, herr⟩ := h.approx
  obtain ⟨z, hz⟩ := hz
  have hper : 0 < period := by
    unfold period
    positivity
  have ht' : |a - α / period * period| ≤ 1 / (10 * (Q : ℝ)^2) := by
    rw [div_mul_cancel₀ _ hper.ne']
    exact ht
  have hn' : 0 < n.natAbs := by
    have hsign := signed_natAbs n
    omega
  by_contra! hsmall
  have hno := convergent_resonance_excluded (θ := α / period)
    h.pos hp hn' hsmall.le herr
  rcases signed_natAbs n with he | he
  · apply hno z a ht'
    rw [← Int.cast_natCast, he, hz]
  · apply hno (-z) a ht'
    rw [← Int.cast_natCast, he, Int.cast_neg, Int.cast_neg, neg_mul, neg_mul, hz]

private lemma resonant_cluster_interval (hQ : 0 < (Q : ℤ)) (i : ℤ) :
    (Q : ℤ) * cluster Q i ≤ 4 * i ∧
      4 * i < (Q : ℤ) * cluster Q i + (Q : ℤ) := by
  have he : (4 * i) % (Q : ℤ) + (Q : ℤ) * cluster Q i = 4 * i :=
    Int.emod_add_mul_ediv _ _
  have hlo := Int.emod_nonneg (4 * i) hQ.ne'
  have hhi := Int.emod_lt_of_pos (4 * i) hQ
  omega

private lemma resonant_cluster_range (hQ : 0 < (Q : ℤ))
    (hr : retained K Q n) :
    cluster Q n ∈ Finset.Icc (-(8 * (K : ℤ))) (8 * (K : ℤ)) := by
  have hb : (n.natAbs : ℤ) ≤ 2 * (K : ℤ) * (Q : ℤ) := by
    exact_mod_cast hr.2
  have hsign := signed_natAbs n
  have hl : -(2 * (K : ℤ) * (Q : ℤ)) ≤ n := by omega
  have hu : n ≤ 2 * (K : ℤ) * (Q : ℤ) := by omega
  obtain ⟨hlo, hhi⟩ := resonant_cluster_interval hQ n
  rw [Finset.mem_Icc]
  constructor
  · by_contra! he
    have he' : cluster Q n + 1 ≤ -(8 * (K : ℤ)) := by omega
    have hm := mul_le_mul_of_nonneg_left he' hQ.le
    linarith only [hm, hl, hhi]
  · by_contra! he
    have hm := mul_lt_mul_of_pos_left he hQ
    linarith only [hm, hu, hlo]

private lemma resonant_cluster_injective (h : Scale α Q)
    {a : ℝ} (ht : |a-α| ≤ width Q)
    (J : Finset ℤ) (hp : ∀ n ∈ J, m n a = 0) :
    Set.InjOn (cluster Q) (↑J : Set ℤ) := by
  have hQ : 0 < (Q : ℤ) := by exact_mod_cast h.pos
  intro i hi j hj he
  by_contra hij
  obtain ⟨u, hu⟩ := resonant_integer (hp i hi)
  obtain ⟨v, hv⟩ := resonant_integer (hp j hj)
  have hres : ∃ z : ℤ, ((i - j : ℤ) : ℝ) * a = (z : ℝ) * period := by
    refine ⟨u - v, ?_⟩
    rw [Int.cast_sub, Int.cast_sub, sub_mul, sub_mul, hu, hv]
  have hsep := resonant_integer_large h ht (sub_ne_zero.mpr hij) hres
  obtain ⟨hi₁, hi₂⟩ := resonant_cluster_interval hQ i
  obtain ⟨hj₁, hj₂⟩ := resonant_cluster_interval hQ j
  rw [he] at hi₁ hi₂
  have hsign := signed_natAbs (i - j)
  omega

theorem resonant_modes (h : Scale α Q) (hk : K ≤ Q)
    {a : ℝ} (ht : |a-α| ≤ width Q)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    (hp : ∀ n ∈ J, m n a = 0) :
    (J.card:ℝ) ≤ (16*K+1:ℝ)*(2*K+1) ∧
      ∀ n ∈ J, Q ≤ 4*n.natAbs := by
  have hQ : 0 < (Q : ℤ) := by exact_mod_cast h.pos
  have hrange : ∀ i ∈ J,
      cluster Q i ∈ Finset.Icc (-(8 * (K : ℤ))) (8 * (K : ℤ)) := by
    intro i hi
    exact resonant_cluster_range hQ (hr i hi)
  have hinj := resonant_cluster_injective h ht J hp
  have hcard : J.card ≤ 16 * K + 1 := by
    calc
      J.card ≤ (Finset.Icc (-(8 * (K : ℤ))) (8 * (K : ℤ))).card :=
        Finset.card_le_card_of_injOn (cluster Q) hrange hinj
      _ = 16 * K + 1 := by
        rw [Int.card_Icc]
        omega
  constructor
  · have hc : (J.card : ℝ) ≤ 16 * (K : ℝ) + 1 := by
      exact_mod_cast hcard
    refine hc.trans ?_
    have hk₀ : (0 : ℝ) ≤ (K : ℝ) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hk₀])
  · intro i hi
    exact resonant_integer_large h ht (hr i hi).1 (resonant_integer (hp i hi))

end Testing

end TwistBand
