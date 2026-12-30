-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}

private lemma uniform_of_geometric_steps {U : Set ℂ}
    {f : ℕ → ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, ∀ y ∈ U, dist (f (n+1) y) (f n y) ≤ A * (1/2:ℝ)^n) :
    ∃ g : ℂ → ℂ, TendstoUniformlyOn f g atTop U := by
  classical
  let tail : ℕ → ℝ := fun n => 2 * A * (1/2:ℝ)^n
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [tail, mul_zero] using hp.const_mul (2 * A)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, tail n < ε :=
    (tendsto_order.1 htail).2 ε hε
  have hdist (y : ℂ) (hy : y ∈ U) (n m : ℕ) (hnm : n ≤ m) :
      dist (f m y) (f n y) ≤ tail n - tail m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      calc
        dist (f (m+1) y) (f n y)
            ≤ dist (f (m+1) y) (f m y) + dist (f m y) (f n y) :=
              dist_triangle _ _ _
        _ ≤ A * (1/2:ℝ)^m + (tail n - tail m) :=
              add_le_add (hf m y hy) ih
        _ = tail n - tail (m+1) := by
              simp only [tail, pow_succ]
              ring
  have hbound (y : ℂ) (hy : y ∈ U) (n m : ℕ) (hnm : n ≤ m) :
      dist (f m y) (f n y) ≤ tail n := by
    have hm : 0 ≤ tail m := by
      dsimp [tail]
      positivity
    exact (hdist y hy n m hnm).trans (sub_le_self _ hm)
  have hlim : ∀ y ∈ U, ∃ z : ℂ, Tendsto (fun n => f n y) atTop (𝓝 z) := by
    intro y hy
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall ε hε)
    refine ⟨N, ?_⟩
    intro m hm n hn
    rcases le_total n m with hnm | hmn
    · exact lt_of_le_of_lt (hbound y hy n m hnm) (hN n hn)
    · rw [dist_comm]
      exact lt_of_le_of_lt (hbound y hy m n hmn) (hN m hm)
  choose! g hg using hlim
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hsmall ε hε] with n hn
  intro y hy
  have hconv : Tendsto (fun m => dist (f m y) (f n y)) atTop
      (𝓝 (dist (g y) (f n y))) :=
    (hg y hy).dist tendsto_const_nhds
  have hle : dist (g y) (f n y) ≤ tail n := by
    apply le_of_tendsto hconv
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hbound y hy n m hm
  simpa only [dist_comm] using (lt_of_le_of_lt hle hn)

theorem uniform_iterate {U : Set ℂ} {T : ℂ → Vec → Vec} (h : MapData q r U T)
    (hv : ∀ n, valid q r U (iterate T n))
    (hd : ∀ n, ∀ y ∈ U, size q (iterate T (n+1) y - iterate T n y) (r*(1/2:ℝ)^n)) :
    ∃ W : ℂ → Vec, ∀ j, AnalyticOnNhd ℂ (fun y => W y j) U ∧
      TendstoUniformlyOn (fun n y => iterate T n y j) (fun y => W y j) atTop U := by
  classical
  have hr : 0 < r := h.radius
  have hs (j n : ℕ) (y : ℂ) (hy : y ∈ U) :
      dist (iterate T (n+1) y j) (iterate T n y j) ≤
        (q:ℝ) * r * (1/2:ℝ)^n := by
    rw [dist_eq_norm, mul_assoc]
    by_cases hj : j < q
    · have hb : 0 ≤ r * (1/2:ℝ)^n := by positivity
      exact (size_bound hb (hd n y hy)).2 j hj
    · have hj' : q ≤ j := le_of_not_gt hj
      rw [((hv (n+1)).1 y hy).1.2 j hj', ((hv n).1 y hy).1.2 j hj',
        sub_self, norm_zero]
      positivity
  have hu : ∀ j : ℕ, ∃ g : ℂ → ℂ,
      TendstoUniformlyOn (fun n y => iterate T n y j) g atTop U := by
    intro j
    exact uniform_of_geometric_steps
      (f := fun n y => iterate T n y j)
      (A := (q:ℝ) * r) (by positivity) (hs j)
  choose g hg using hu
  refine ⟨fun y j => g j y, ?_⟩
  intro j
  refine ⟨?_, hg j⟩
  have hop : IsOpen U := h.op
  have hdiff (n : ℕ) : DifferentiableOn ℂ (fun y => iterate T n y j) U := by
    intro y hy
    exact ((hv n).2 j y hy).differentiableAt.differentiableWithinAt
  have hev : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun y => iterate T n y j) U :=
    Eventually.of_forall hdiff
  have hgdiff : DifferentiableOn ℂ (g j) U := by
    apply (hg j).tendstoLocallyUniformlyOn.differentiableOn <;> assumption
  exact hgdiff.analyticOnNhd hop

end Chain

end TwistBand
