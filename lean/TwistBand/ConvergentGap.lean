-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private lemma convergent_integer_gap {p : ℤ} {q n : ℕ}
    (hp : IsCoprime p (q : ℤ)) (hn : 0 < n) (hs : 2*n ≤ q) (z : ℤ) :
    (1 : ℝ) ≤ |(n : ℝ) * (p : ℝ) - (z : ℝ) * (q : ℝ)| := by
  have hlt : n < q := by omega
  have hne : (n : ℤ) * p - z * (q : ℤ) ≠ 0 := by
    intro he
    obtain ⟨a, b, hab⟩ := hp
    have hd : (q : ℤ) ∣ (n : ℤ) := by
      refine ⟨a * z + b * (n : ℤ), ?_⟩
      calc
        (n : ℤ) = (n : ℤ) * (a * p + b * (q : ℤ)) := by
          rw [hab, mul_one]
        _ = a * ((n : ℤ) * p) + (q : ℤ) * (b * (n : ℤ)) := by ring
        _ = (q : ℤ) * (a * z + b * (n : ℤ)) := by
          rw [sub_eq_zero.mp he]
          ring
    have hd' : q ∣ n := by exact_mod_cast hd
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hn hd')
  have hpos : 0 < |(n : ℤ) * p - z * (q : ℤ)| := abs_pos.mpr hne
  have hi : (1 : ℤ) ≤ |(n : ℤ) * p - z * (q : ℤ)| := by omega
  exact_mod_cast hi

private lemma convergent_scaled_error {x y : ℝ} {q n : ℕ}
    (hq : 0 < q) (hs : 2*n ≤ q)
    (h : |x - y| ≤ 1 / (q : ℝ)^2) :
    |(n : ℝ) * (x - y)| ≤ 1 / (2 * (q : ℝ)) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnr : 0 ≤ (n : ℝ) := by positivity
  have hsr : 2 * (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs
  rw [abs_mul, abs_of_nonneg hnr]
  calc
    _ ≤ (n : ℝ) * (1 / (q : ℝ)^2) :=
      mul_le_mul_of_nonneg_left h hnr
    _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsr]) (by positivity)
    _ = 1 / (2 * (q : ℝ)) := by
      field_simp <;> ring

theorem convergent_grid_lower {θ : ℝ} {p : ℤ} {q n : ℕ}
    (hq : 0 < q) (hp : IsCoprime p (q : ℤ)) (hn : 0 < n) (hs : 2*n ≤ q)
    (herr : |θ - p / (q : ℝ)| ≤ 1 / (q : ℝ)^2) (z : ℤ) :
    period / (2 * (q : ℝ)) ≤ |(n : ℝ) * (θ * period) - (z : ℝ) * period| := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hper : 0 < period := by
    unfold period
    positivity
  have hgrid : 1 / (q : ℝ) ≤ |(n : ℝ) * (p / (q : ℝ)) - (z : ℝ)| := by
    apply (div_le_iff₀ hqr).2
    calc
      (1 : ℝ) ≤ |(n : ℝ) * (p : ℝ) - (z : ℝ) * (q : ℝ)| :=
        convergent_integer_gap hp hn hs z
      _ = |((n : ℝ) * (p / (q : ℝ)) - (z : ℝ)) * (q : ℝ)| := by
        congr 1
        field_simp <;> ring
      _ = |(n : ℝ) * (p / (q : ℝ)) - (z : ℝ)| * (q : ℝ) := by
        rw [abs_mul, abs_of_pos hqr]
  have hsmall := convergent_scaled_error hq hs herr
  have htri : 1 / (q : ℝ) ≤
      |(n : ℝ) * θ - (z : ℝ)| + |(n : ℝ) * (θ - p / (q : ℝ))| := by
    calc
      1 / (q : ℝ) ≤ |(n : ℝ) * (p / (q : ℝ)) - (z : ℝ)| := hgrid
      _ = |((n : ℝ) * θ - (z : ℝ)) + -((n : ℝ) * (θ - p / (q : ℝ)))| := by
        congr 1
        ring
      _ ≤ |(n : ℝ) * θ - (z : ℝ)| + |-((n : ℝ) * (θ - p / (q : ℝ)))| :=
        abs_add_le _ _
      _ = |(n : ℝ) * θ - (z : ℝ)| + |(n : ℝ) * (θ - p / (q : ℝ))| := by
        rw [abs_neg]
  have hhalf : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by
    field_simp <;> ring
  have hbase : 1 / (2 * (q : ℝ)) ≤ |(n : ℝ) * θ - (z : ℝ)| := by
    linarith only [htri, hsmall, hhalf]
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos hper]
  calc
    period / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) * period := by ring
    _ ≤ |(n : ℝ) * θ - (z : ℝ)| * period :=
      mul_le_mul_of_nonneg_right hbase hper.le

theorem convergent_resonance_excluded {θ : ℝ} {p : ℤ} {q n : ℕ}
    (hq : 0 < q) (hp : IsCoprime p (q : ℤ)) (hn : 0 < n) (hs : 4*n ≤ q)
    (herr : |θ - p / (q : ℝ)| ≤ 1 / (q : ℝ)^2) (z : ℤ) (t : ℝ)
    (ht : |t - θ*period| ≤ 1 / (10 * (q : ℝ)^2)) :
    (n : ℝ)*t ≠ (z : ℝ)*period := by
  have hs' : 2*n ≤ q := by omega
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hper : 1 < period := by
    unfold period
    linarith [Real.pi_gt_three]
  have ht' : |t - θ * period| ≤ 1 / (q : ℝ)^2 := by
    refine ht.trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith [sq_nonneg (q : ℝ)]
  have hsmall := convergent_scaled_error hq hs' ht'
  have hsep := convergent_grid_lower hq hp hn hs' herr z
  intro heq
  rw [← heq, abs_sub_comm, ← mul_sub] at hsep
  have hstrict : 1 / (2 * (q : ℝ)) < period / (2 * (q : ℝ)) :=
    div_lt_div_of_pos_right hper (by positivity)
  exact (not_le_of_gt hstrict) (hsep.trans hsmall)

end TwistBand
