-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}

private lemma eventually_size_sub {X : ℕ → Vec} {G : Vec}
    (hlim : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (G j)))
    (hq : 0 < q) (hb : 0 < b) :
    ∀ᶠ n in atTop, size q (X n - G) b := by
  have hsum : ∀ k : ℕ, Tendsto
      (fun n => ∑ j ∈ Finset.range k, ‖X n j - G j‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact tendsto_const_nhds
    | succ k ih =>
      have hconst : Tendsto (fun _ : ℕ => G k) atTop (𝓝 (G k)) :=
        tendsto_const_nhds
      have hk : Tendsto (fun n => ‖X n k - G k‖ ^ 2)
          atTop (𝓝 (0 : ℝ)) := by
        simpa using ((hlim k).sub hconst).norm.pow 2
      simpa only [Finset.sum_range_succ, add_zero] using ih.add hk
  have hpos : 0 < (q : ℝ) * b ^ 2 := by positivity
  simp only [size, Pi.sub_apply]
  filter_upwards [(tendsto_order.1 (hsum q)).2 _ hpos] with n hn
  exact le_of_lt hn

theorem limit_fixed {U : Set ℂ} {T : ℂ → Vec → Vec} (h : MapData q r U T)
    (hl : LipschitzHalf q r U T) (hv : ∀ n, valid q r U (iterate T n))
    {y : ℂ} (hy : y ∈ U) {G : Vec} (hg : fixed q G) (hg' : size q G r)
    (hlim : ∀ j, Tendsto (fun n => iterate T n y j) atTop (𝓝 (G j))) :
    T y G = G := by
  have hr := h.radius
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.count
  funext j
  by_cases hj : j < q
  · have hshift : Tendsto (fun n : ℕ => n.succ) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro m
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hn.trans (Nat.le_succ n)
    have ht : Tendsto (fun n => T y (iterate T n y) j)
        atTop (𝓝 (G j)) := by
      simpa only [Function.comp_def, iterate, Function.iterate_succ_apply']
        using (hlim j).comp hshift
    refine tendsto_nhds_unique ?_ ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    let b : ℝ := min (2*r) (ε / (q : ℝ))
    have hb : 0 < b := lt_min (by positivity) (div_pos hε hq)
    have hbr : b ≤ 2*r := min_le_left _ _
    have hbe : (q : ℝ)*b ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ hq).mp (min_le_right _ _)
    have he : ∀ᶠ n in atTop, size q (iterate T n y - G) b :=
      eventually_size_sub (X := fun n => iterate T n y) hlim h.count hb
    filter_upwards [he] with n hn
    obtain ⟨hd, hs⟩ := (hv n).1 y hy
    have hstep :=
      hl y hy (iterate T n y) G hd hg hs hg' b hb hbr hn
    have hc := (size_bound (half_pos hb).le hstep).2 j hj
    rw [Pi.sub_apply] at hc
    rw [dist_eq_norm]
    exact hc.trans_lt (by linarith only [hbe, hε])
  · have hj' : q ≤ j := le_of_not_gt hj
    have htg := (h.maps y hy G hg (hg'.mono hr.le (by linarith))).1
    exact (htg.2 j hj').trans (hg.2 j hj').symm

end Chain

end TwistBand
