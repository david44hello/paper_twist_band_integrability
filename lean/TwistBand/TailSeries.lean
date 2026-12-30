-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Strip

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Spectral Cutoff

private lemma sum_le_of_tail_index
    {c : ℤ → ℂ} {g : ℕ → ℝ} {B : ℝ}
    (hg : HasSum g B) (hg₀ : ∀ k, 0 ≤ g k)
    (p : ℕ → ℤ) (hp : ∀ k, ‖c (p k)‖ ≤ g k)
    (i : ℤ → ℕ) (u : Finset ℤ)
    (hi : ∀ n ∈ u, p (i n) = n) :
    ∑ n ∈ u, ‖c n‖ ≤ B := by
  have hinj : Set.InjOn i (↑u : Set ℤ) := by
    intro a ha b hb he
    exact (hi a ha).symm.trans ((congrArg p he).trans (hi b hb))
  calc
    ∑ n ∈ u, ‖c n‖ ≤ ∑ n ∈ u, g (i n) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      simpa only [hi n hn] using hp (i n)
    _ = ∑ k ∈ u.image i, g k := (Finset.sum_image hinj).symm
    _ ≤ ∑' k, g k := hg.summable.sum_le_tsum _ (fun k _ => hg₀ k)
    _ = B := hg.tsum_eq

private lemma finite_two_tails
    {N : ℤ} {c : ℤ → ℂ} {g : ℕ → ℝ} {B : ℝ}
    (hg : HasSum g B) (hg₀ : ∀ k, 0 ≤ g k)
    (hp : ∀ k : ℕ, ‖c (N + 1 + (k : ℤ))‖ ≤ g k)
    (hn : ∀ k : ℕ, ‖c (-(N + 1 + (k : ℤ)))‖ ≤ g k)
    (t : Finset ℤ) :
    ∑ n ∈ t \ Finset.Icc (-N) N, ‖c n‖ ≤ B + B := by
  let u := t \ Finset.Icc (-N) N
  change (∑ n ∈ u, ‖c n‖) ≤ B + B
  rw [← Finset.sum_filter_add_sum_filter_not u (fun n => N < n)]
  apply add_le_add
  · refine sum_le_of_tail_index hg hg₀
      (fun k => N + 1 + (k : ℤ)) hp
      (fun n => (n - (N + 1)).toNat) _ ?_
    intro n hmem
    have hlt := (Finset.mem_filter.mp hmem).2
    change N < n at hlt
    change N + 1 + ((n - (N + 1)).toNat : ℤ) = n
    omega
  · refine sum_le_of_tail_index hg hg₀
      (fun k => -(N + 1 + (k : ℤ))) hn
      (fun n => (-n - (N + 1)).toNat) _ ?_
    intro n hmem
    obtain ⟨hu, hle⟩ := Finset.mem_filter.mp hmem
    change n ∈ t \ Finset.Icc (-N) N at hu
    have hout := (Finset.mem_sdiff.mp hu).2
    rw [Finset.mem_Icc] at hout
    change ¬ N < n at hle
    change -(N + 1 + ((-n - (N + 1)).toNat : ℤ)) = n
    omega

private lemma summable_of_uniform_tail_bound
    {c : ℤ → ℂ} {S : Finset ℤ} {B : ℝ}
    (ht : ∀ t : Finset ℤ, ∑ n ∈ t \ S, ‖c n‖ ≤ B) :
    Summable c ∧ ‖(∑' n : ℤ, c n) - ∑ n ∈ S, c n‖ ≤ B := by
  let F : Finset ℤ → ℝ := fun t => ∑ n ∈ t, ‖c n‖
  have hmono : Monotone F := by
    intro u v huv
    change (∑ n ∈ u, ‖c n‖) ≤ ∑ n ∈ v, ‖c n‖
    exact Finset.sum_le_sum_of_subset_of_nonneg huv
      (fun n _ _ => norm_nonneg _)
  have hb : BddAbove (Set.range F) := by
    refine ⟨B + F S, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hS : S ⊆ t ∪ S := Finset.subset_union_right
    calc
      F t ≤ F (t ∪ S) := hmono Finset.subset_union_left
      _ = (∑ n ∈ (t ∪ S) \ S, ‖c n‖) + F S := by
        unfold F
        exact (Finset.sum_sdiff hS).symm
      _ ≤ B + F S := add_le_add (ht _) le_rfl
  have hnorm : HasSum (fun n => ‖c n‖) (⨆ t, F t) :=
    tendsto_atTop_ciSup hmono hb
  have hsum : Summable c := hnorm.summable.of_norm
  refine ⟨hsum, ?_⟩
  have hlim : Tendsto (fun t : Finset ℤ => ∑ n ∈ t, c n)
      atTop (𝓝 (∑' n : ℤ, c n)) := hsum.hasSum
  have hconst : Tendsto (fun _ : Finset ℤ => ∑ n ∈ S, c n)
      atTop (𝓝 (∑ n ∈ S, c n)) := tendsto_const_nhds
  apply le_of_tendsto (hlim.sub hconst).norm
  filter_upwards [eventually_ge_atTop S] with t hst
  change ‖(∑ n ∈ t, c n) - ∑ n ∈ S, c n‖ ≤ B
  have heq : (∑ n ∈ t \ S, c n) + (∑ n ∈ S, c n) = ∑ n ∈ t, c n :=
    Finset.sum_sdiff hst
  rw [← heq, add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (ht t)

theorem geometric_tail {s r M : ℝ} (hs : 0 < s) (hr : s < r) (hm : 0 ≤ M)
    (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ M * Real.exp (-(r-s) * |(n : ℝ)|)) :
    Summable c ∧
    ‖(∑' n : ℤ, c n) - ∑ n ∈ supported (s/16), c n‖ ≤
      2*M*Real.exp (-(r-s)*(16/s)) / (1-Real.exp (-(r-s))) := by
  let N : ℤ := ⌊16 / s⌋
  have hS : supported (s/16) = Finset.Icc (-N) N := by
    simp only [supported, N, inv_div]
  have hfloor : 16 / s < (N : ℝ) + 1 := Int.lt_floor_add_one _
  let q := Real.exp (-(r-s))
  let A := M * Real.exp (-(r-s)*(16/s))
  let g : ℕ → ℝ := fun k => A * q ^ k
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := by
    unfold q
    rw [Real.exp_lt_one_iff]
    linarith
  have hA : 0 ≤ A := mul_nonneg hm (Real.exp_pos _).le
  have hg₀ : ∀ k, 0 ≤ g k := by
    intro k
    exact mul_nonneg hA (pow_nonneg hq₀ k)
  have hg : HasSum g (A / (1-q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left A
  have hterm (n : ℤ) (k : ℕ)
      (hk : 16 / s + (k : ℝ) ≤ |(n : ℝ)|) :
      ‖c n‖ ≤ g k := by
    calc
      ‖c n‖ ≤ M * Real.exp (-(r-s) * |(n : ℝ)|) := hc n
      _ ≤ M * Real.exp (-(r-s) * (16/s + (k : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hm
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hk (by linarith))
      _ = g k := by
        dsimp only [g, A, q]
        rw [mul_add, Real.exp_add, mul_comm (-(r-s)) (k : ℝ),
          Real.exp_nat_mul, mul_assoc]
  have hp (k : ℕ) : ‖c (N + 1 + (k : ℤ))‖ ≤ g k := by
    apply hterm
    refine le_trans ?_ (le_abs_self _)
    push_cast
    linarith only [hfloor]
  have hn (k : ℕ) : ‖c (-(N + 1 + (k : ℤ)))‖ ≤ g k := by
    apply hterm
    refine le_trans ?_ (neg_le_abs _)
    push_cast
    linarith only [hfloor]
  have hbound :
      2*M*Real.exp (-(r-s)*(16/s)) / (1-Real.exp (-(r-s))) =
        A / (1-q) + A / (1-q) := by
    dsimp only [A, q]
    ring
  rw [hS, hbound]
  apply summable_of_uniform_tail_bound
  exact finite_two_tails hg hg₀ hp hn

end TwistBand
