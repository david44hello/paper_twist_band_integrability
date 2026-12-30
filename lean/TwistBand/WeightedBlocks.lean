-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Divisors
public import TwistBand.Grid

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Divisors

private lemma weight_sum_erase_zero (α η : ℝ) (Q : ℕ) (J : Finset ℤ) :
    ∑ n ∈ J, weight α Q η n =
      ∑ n ∈ J.erase 0, weight α Q η n := by
  symm
  apply Finset.sum_subset (Finset.erase_subset _ _)
  intro n hn hne
  have hzero : n = 0 := by
    by_contra h
    exact hne (Finset.mem_erase.mpr ⟨h, hn⟩)
  subst n
  simp [weight, multiplier, Spectral.wave]

private lemma block_bounds {Q k : ℕ} {n : ℤ} (hQ : 0 < Q)
    (h : block Q n = k) :
    (k : ℝ) * (Q : ℝ) ≤ |(n : ℝ)| ∧ n.natAbs ≤ (k+1)*Q := by
  change n.natAbs / Q = k at h
  subst k
  constructor
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast Nat.div_mul_le_self n.natAbs Q
  · exact Nat.le_of_lt
      ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self (n.natAbs / Q)))

private lemma weight_block_le {α η : ℝ} {Q k : ℕ} {n : ℤ}
    (hQ : 0 < Q) (hη : 0 < η) (h : block Q n = k) :
    weight α Q η n ≤
      Real.exp (-2*η*k) * (‖multiplier α n‖^2)⁻¹ := by
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hexp :
      Real.exp (-2*η*|(n : ℝ)| / Q) ≤ Real.exp (-2*η*k) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hQr).mpr
    rw [mul_assoc (-2 * η) (k : ℝ) (Q : ℝ)]
    exact mul_le_mul_of_nonpos_left (block_bounds hQ h).1 (by linarith)
  unfold weight
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hexp (by positivity)

private lemma sum_weight_block_le {α c η : ℝ} {B Q : ℕ}
    (hQ : 0 < Q) (hη : 0 < η) (hg : gridBound α c B Q)
    (k : ℕ) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ block Q n = k) :
    ∑ n ∈ s, weight α Q η n ≤
      c * (Q : ℝ)^2 * (Real.exp (-2*η*k) * ((k : ℝ)+1)^B) := by
  have hgrid :
      (∑ n ∈ s, (‖multiplier α n‖^2)⁻¹) ≤
        c * (Q : ℝ)^2 * ((k : ℝ)+1)^B := by
    apply hg k s
    intro n hn
    exact ⟨(hs n hn).1, (block_bounds hQ (hs n hn).2).2⟩
  calc
    ∑ n ∈ s, weight α Q η n
        ≤ ∑ n ∈ s, Real.exp (-2*η*k) * (‖multiplier α n‖^2)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          exact weight_block_le hQ hη (hs n hn).2
    _ = Real.exp (-2*η*k) * ∑ n ∈ s, (‖multiplier α n‖^2)⁻¹ := by
          rw [Finset.mul_sum]
    _ ≤ Real.exp (-2*η*k) * (c * (Q : ℝ)^2 * ((k : ℝ)+1)^B) :=
          mul_le_mul_of_nonneg_left hgrid (Real.exp_pos _).le
    _ = c * (Q : ℝ)^2 * (Real.exp (-2*η*k) * ((k : ℝ)+1)^B) := by
          ring

private lemma summable_shifted_inverse_square :
    Summable (fun k : ℕ => 1 / ((k : ℝ)+1)^2) := by
  have h : Summable (fun k : ℕ => 1 / (k : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 h

theorem sum_of_blocks {α c : ℝ} {B : ℕ} (hc : 0 < c)
    (decay : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k : ℕ,
      Real.exp (-2*η*k) * ((k : ℝ)+1)^B ≤ C * (η⁻¹)^(B+2) / ((k : ℝ)+1)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → gridBound α c B Q →
      weightedBound α C (B+2) Q := by
  obtain ⟨D, hD, hdecay⟩ := decay
  let f : ℕ → ℝ := fun k => 1 / ((k : ℝ)+1)^2
  have hf : Summable f := summable_shifted_inverse_square
  have hfpos : ∀ k : ℕ, 0 < f k := by
    intro k
    unfold f
    positivity
  have hS : 0 < ∑' k : ℕ, f k := by
    apply lt_of_lt_of_le (hfpos 0)
    exact hf.le_tsum 0 (fun k _ => (hfpos k).le)
  refine ⟨c * D * (∑' k : ℕ, f k), by positivity, ?_⟩
  intro Q hQ hg η hη hη1
  let A : ℝ := c * (Q : ℝ)^2 * (D * (η⁻¹)^(B+2))
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hblock : ∀ k : ℕ, ∀ s : Finset ℤ,
      (∀ n ∈ s, n ≠ 0 ∧ block Q n = k) →
      ∑ n ∈ s, weight α Q η n ≤ A * f k := by
    intro k s hs
    calc
      ∑ n ∈ s, weight α Q η n
          ≤ c * (Q : ℝ)^2 * (Real.exp (-2*η*k) * ((k : ℝ)+1)^B) :=
            sum_weight_block_le hQ hη hg k s hs
      _ ≤ c * (Q : ℝ)^2 * (D * (η⁻¹)^(B+2) / ((k : ℝ)+1)^2) :=
            mul_le_mul_of_nonneg_left (hdecay η hη hη1 k) (by positivity)
      _ = A * f k := by
            unfold A f
            ring
  have hnonneg : ∀ n : ℤ, 0 ≤ weight α Q η n := by
    intro n
    unfold weight
    positivity
  have hfin : ∀ J : Finset ℤ,
      ∑ n ∈ J, weight α Q η n ≤
        c * D * (∑' k : ℕ, f k) * (Q : ℝ)^2 * (η⁻¹)^(B+2) := by
    intro J
    let s := J.erase 0
    calc
      ∑ n ∈ J, weight α Q η n
          = ∑ n ∈ s, weight α Q η n :=
            weight_sum_erase_zero α η Q J
      _ = ∑ k ∈ s.image (block Q),
            ∑ n ∈ s with block Q n = k, weight α Q η n := by
            symm
            apply Finset.sum_fiberwise_of_maps_to
            intro n hn
            exact Finset.mem_image.mpr ⟨n, hn, rfl⟩
      _ ≤ ∑ k ∈ s.image (block Q), A * f k := by
            apply Finset.sum_le_sum
            intro k _
            apply hblock
            intro n hn
            obtain ⟨hns, hnk⟩ := Finset.mem_filter.mp hn
            exact ⟨(Finset.mem_erase.mp hns).1, hnk⟩
      _ = A * ∑ k ∈ s.image (block Q), f k := by
            rw [Finset.mul_sum]
      _ ≤ A * (∑' k : ℕ, f k) := by
            apply mul_le_mul_of_nonneg_left _ hA
            exact hf.sum_le_tsum _ (fun k _ => (hfpos k).le)
      _ = c * D * (∑' k : ℕ, f k) * (Q : ℝ)^2 * (η⁻¹)^(B+2) := by
            unfold A
            ring
  have hw : Summable (weight α Q η) :=
    summable_of_sum_le hnonneg hfin
  refine ⟨hw, ?_⟩
  exact le_of_tendsto hw.hasSum (Filter.Eventually.of_forall hfin)

end TwistBand
