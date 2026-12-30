-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.DigitSum

/-!
The summed weights estimate of §6, using real-valued series.
All inner series are proved summable before their sums are compared.
The two inequalities on ξ already imply 1 / 2 < σ.

-/

/-- The shifted digit series converges by the
[real p-series criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/PSeries.html#Real.summable_nat_rpow). -/
theorem summable_digit_series {ξ : ℝ} (hξ : 0 < ξ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-1 - ξ)) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - ξ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff
      (f := fun n : ℕ => (n : ℝ) ^ (-1 - ξ)) 1).mpr hs

/-- The sum of the products of independent digit weights is the corresponding
power of the one-digit sum. The empty word contributes one. -/
theorem hasSum_word_products {f : ℕ → ℝ} (hf : Summable f)
    (hf₀ : ∀ n, 0 ≤ f n) (j : ℕ) :
    HasSum (fun d : Fin j → ℕ => ∏ i, f (d i))
      ((∑' n : ℕ, f n) ^ j) := by
  induction j with
  | zero =>
      simpa only [Fin.prod_univ_zero, pow_zero] using
        (hasSum_unique (fun d : Fin 0 → ℕ => ∏ i, f (d i)))
  | succ j ih =>
      have hpair := hf.hasSum.mul ih
        (hf.mul_of_nonneg ih.summable hf₀
          (fun d => Finset.prod_nonneg (fun i _ => hf₀ (d i))))
      have hword :=
        (Fin.consEquiv (n := j) (fun _ => ℕ)).symm.hasSum_iff.mpr hpair
      rw [pow_succ']
      refine hword.congr_fun ?_
      intro d
      exact Fin.prod_univ_succ (fun i => f (d i))

/-- The product lower bound for a denominator gives a product upper bound
after raising it to the negative exponent. -/
theorem denominator_rpow_le {ξ : ℝ} (hξ : 0 < ξ)
    {j : ℕ} (d : Fin j → ℕ) {b : ℕ}
    (hb : (∏ i, (d i + 1)) ≤ b) :
    (b : ℝ) ^ (-1 - ξ) ≤
      ∏ i, ((d i : ℝ) + 1) ^ (-1 - ξ) := by
  have hcast : ((∏ i, (d i + 1) : ℕ) : ℝ) ≤ (b : ℝ) :=
    Nat.cast_le.mpr hb
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hcast
  have hpos : ∀ i, 0 < (d i : ℝ) + 1 := by
    intro i
    positivity
  rw [Real.finsetProd_rpow Finset.univ
    (fun i => (d i : ℝ) + 1) (fun i _ => (hpos i).le) (-1 - ξ)]
  exact Real.rpow_le_rpow_of_nonpos
    (Finset.prod_pos (fun i _ => hpos i)) hcast (by linarith)

/-- Split the exponent as
`-2 * σ = -(2 * σ - 1 - ξ) + (-1 - ξ)`.
The first factor is controlled by the exponential cutoff. -/
theorem weight_le_of_exp_lt {σ ξ t x : ℝ}
    (hlt : ξ < 2 * σ - 1) (hx : Real.exp t < x) :
    (x ^ (-2 : ℤ)) ^ σ ≤
      Real.exp (-(2 * σ - 1 - ξ) * t) * x ^ (-1 - ξ) := by
  have hx₀ : 0 < x := (Real.exp_pos t).trans hx
  have he :
      ((-2 : ℤ) : ℝ) * σ = -(2 * σ - 1 - ξ) + (-1 - ξ) := by
    push_cast
    ring
  rw [← Real.rpow_intCast x (-2), ← Real.rpow_mul hx₀.le,
    he, Real.rpow_add hx₀]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx₀.le _)
  rw [mul_comm (-(2 * σ - 1 - ξ)) t, Real.exp_mul]
  exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos t) hx.le (by linarith)

/-- Nonnegativity of the weight of a denominator. -/
theorem weight_nonneg (b : ℕ) (σ : ℝ) :
    0 ≤ ((b : ℝ) ^ (-2 : ℤ)) ^ σ :=
  Real.rpow_nonneg (zpow_nonneg (Nat.cast_nonneg b) (-2 : ℤ)) σ

/-- A geometric summability criterion for the upper bound in §6. -/
theorem summable_exp_mul_pow {δ A C : ℝ} (hC : 0 ≤ C)
    (hA : Real.log C < δ * A) :
    Summable (fun j : ℕ => Real.exp (-δ * A * (j : ℝ)) * C ^ j) := by
  have hr : Real.exp (-δ * A) * C < 1 := by
    rw [neg_mul, Real.exp_neg, inv_mul_lt_one₀ (Real.exp_pos _)]
    exact Real.lt_exp_of_log_lt hA
  have hr₀ : 0 ≤ Real.exp (-δ * A) * C :=
    mul_nonneg (Real.exp_pos _).le hC
  refine (summable_geometric_of_lt_one hr₀ hr).congr ?_
  intro j
  rw [mul_pow, Real.exp_mul (-δ * A) (j : ℝ), Real.rpow_natCast]

variable (q : (j : ℕ) → (Fin j → ℕ) → ℕ)

/-- Words of length `j` whose denominator exceeds the cutoff.
The positive digit at position `i` is encoded by `d i + 1`. -/
abbrev LargeWord (A : ℝ) (j : ℕ) :=
  {d : Fin j → ℕ // Real.exp (A * (j : ℝ)) < (q j d : ℝ)}

variable (hq : ∀ (j : ℕ) (d : Fin j → ℕ),
  (∏ i, (d i + 1)) ≤ q j d)

include hq

/-- The unrestricted denominator series converges and is bounded by
the `j`th power of the digit series. -/
theorem denominator_sum_le {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) :
    Summable (fun d : Fin j → ℕ => (q j d : ℝ) ^ (-1 - ξ)) ∧
    (∑' d : Fin j → ℕ, (q j d : ℝ) ^ (-1 - ξ)) ≤
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)) ^ j := by
  have h₀ : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-1 - ξ) := by
    intro n
    exact Real.rpow_nonneg (by positivity) _
  have hp := hasSum_word_products (summable_digit_series hξ) h₀ j
  have hle : ∀ d : Fin j → ℕ,
      (q j d : ℝ) ^ (-1 - ξ) ≤
        ∏ i, ((d i : ℝ) + 1) ^ (-1 - ξ) :=
    fun d => denominator_rpow_le hξ d (hq j d)
  have hs : Summable (fun d : Fin j → ℕ => (q j d : ℝ) ^ (-1 - ξ)) :=
    Summable.of_nonneg_of_le
      (fun d => Real.rpow_nonneg (Nat.cast_nonneg (q j d)) _)
      hle hp.summable
  exact ⟨hs, hasSum_le hle hs.hasSum hp⟩

/-- The summed weights estimate of §6, including convergence of the
restricted series for every length and every real cutoff parameter. -/
theorem largeWord_estimate {σ ξ : ℝ}
    (hξ : 0 < ξ) (hlt : ξ < 2 * σ - 1) (A : ℝ) (j : ℕ) :
    Summable (fun d : LargeWord q A j =>
      ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) ∧
    (∑' d : LargeWord q A j, ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) ≤
      Real.exp (-(2 * σ - 1 - ξ) * A * (j : ℝ)) *
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)) ^ j := by
  obtain ⟨hs, hbound⟩ := denominator_sum_le q hq hξ j
  let c := Real.exp (-(2 * σ - 1 - ξ) * A * (j : ℝ))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hcut : ∀ d : LargeWord q A j,
      ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ ≤
        c * (q j d.val : ℝ) ^ (-1 - ξ) := by
    intro d
    dsimp only [c]
    rw [mul_assoc (-(2 * σ - 1 - ξ)) A (j : ℝ)]
    exact weight_le_of_exp_lt hlt d.property
  have hinj : Function.Injective (fun d : LargeWord q A j => d.val) :=
    Subtype.val_injective
  have hm := hs.hasSum.mul_left c
  have hw : Summable (fun d : LargeWord q A j =>
      ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) :=
    Summable.of_nonneg_of_le
      (fun d => weight_nonneg (q j d.val) σ)
      hcut (hm.summable.comp_injective hinj)
  refine ⟨hw, ?_⟩
  calc
    _ ≤ c * (∑' d : Fin j → ℕ, (q j d : ℝ) ^ (-1 - ξ)) := by
      refine hasSum_le_inj (fun d : LargeWord q A j => d.val)
        hinj ?_ hcut hw.hasSum hm
      intro d _
      exact mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg (q j d)) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc

/-- The explicit condition on `A` makes the level bounds a summable
geometric series. -/
theorem summable_largeWord_sums {σ ξ A : ℝ}
    (hξ : 0 < ξ) (hlt : ξ < 2 * σ - 1)
    (hA : Real.log (∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)) <
      (2 * σ - 1 - ξ) * A) :
    Summable (fun j : ℕ =>
      ∑' d : LargeWord q A j, ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) := by
  have hC : 0 ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)) := by
    apply tsum_nonneg
    intro n
    exact Real.rpow_nonneg (by positivity) _
  refine Summable.of_nonneg_of_le ?_
    (fun j => (largeWord_estimate q hq hξ hlt A j).2)
    (summable_exp_mul_pow hC hA)
  intro j
  exact tsum_nonneg (fun d => weight_nonneg (q j d.val) σ)

/-- The same weights form a summable family indexed jointly by the
length and the word. -/
theorem summable_largeWords {σ ξ A : ℝ}
    (hξ : 0 < ξ) (hlt : ξ < 2 * σ - 1)
    (hA : Real.log (∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)) <
      (2 * σ - 1 - ξ) * A) :
    Summable (fun p : (Σ j : ℕ, LargeWord q A j) =>
      ((q p.1 p.2.val : ℝ) ^ (-2 : ℤ)) ^ σ) := by
  have h₀ : ∀ p : (Σ j : ℕ, LargeWord q A j),
      0 ≤ ((q p.1 p.2.val : ℝ) ^ (-2 : ℤ)) ^ σ :=
    fun p => weight_nonneg (q p.1 p.2.val) σ
  refine (summable_sigma_of_nonneg h₀).mpr ⟨?_, ?_⟩
  · intro j
    exact (largeWord_estimate q hq hξ hlt A j).1
  · exact summable_largeWord_sums q hq hξ hlt hA

/-- For every admissible pair of exponents, all sufficiently large
positive cutoff parameters give summability over the word lengths. -/
theorem exists_cutoff_of_exponents {σ ξ : ℝ}
    (hξ : 0 < ξ) (hlt : ξ < 2 * σ - 1) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      Summable (fun j : ℕ =>
        ∑' d : LargeWord q A j, ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) := by
  let C := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-1 - ξ)
  have hδ : 0 < 2 * σ - 1 - ξ := sub_pos.mpr hlt
  obtain ⟨A₀, hA₀⟩ :=
    exists_gt (max (0 : ℝ) (Real.log C / (2 * σ - 1 - ξ)))
  refine ⟨A₀, lt_of_le_of_lt (le_max_left _ _) hA₀, ?_⟩
  intro A hA
  have hdiv : Real.log C / (2 * σ - 1 - ξ) < A :=
    lt_of_le_of_lt (le_max_right _ _) (hA₀.trans_le hA)
  apply summable_largeWord_sums q hq hξ hlt
  rw [mul_comm (2 * σ - 1 - ξ) A]
  exact (div_lt_iff₀ hδ).mp hdiv

/-- The conclusion of the summed weights argument in §6.
Choose ξ halfway between zero and `2 * σ - 1`. -/
theorem exists_cutoff {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      Summable (fun j : ℕ =>
        ∑' d : LargeWord q A j, ((q j d.val : ℝ) ^ (-2 : ℤ)) ^ σ) := by
  have hξ : 0 < (2 * σ - 1) / 2 := by linarith
  have hlt : (2 * σ - 1) / 2 < 2 * σ - 1 := by linarith
  exact exists_cutoff_of_exponents q hq hξ hlt

end TwistBand.DigitSum
