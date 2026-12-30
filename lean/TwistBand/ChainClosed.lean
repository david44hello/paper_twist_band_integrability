-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainMap

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain
variable {q : ℕ} {a B F D G : Vec} {M b c r : ℝ}

private lemma chain_sum_limit {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E]
    (q : ℕ) (f : ℕ → ℕ → E) (g : ℕ → E)
    (hf : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 (g j))) :
    Tendsto (fun n => ∑ j ∈ Finset.range q, f n j) atTop
      (𝓝 (∑ j ∈ Finset.range q, g j)) := by
  induction q with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf k)

private lemma chain_limit_zero {f : ℕ → ℂ} {z : ℂ}
    (hf : Tendsto f atTop (𝓝 z)) (hz : ∀ n, f n = 0) :
    z = 0 := by
  apply tendsto_nhds_unique hf
  rw [show f = (fun _ : ℕ => (0 : ℂ)) from funext hz]
  exact tendsto_const_nhds

theorem closed_size {D : ℕ → Vec} {G : Vec}
    (h : ∀ n, fixed q (D n) ∧ size q (D n) r)
    (hlim : ∀ j, Tendsto (fun n => D n j) atTop (𝓝 (G j))) :
    fixed q G ∧ size q G r := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have ht : Tendsto (fun n => total q (D n)) atTop (𝓝 (total q G)) :=
      chain_sum_limit q D G hlim
    exact chain_limit_zero ht (fun n => (h n).1.1)
  · intro j hj
    exact chain_limit_zero (hlim j) (fun n => (h n).1.2 j hj)
  · have hs : Tendsto (fun n => ∑ j ∈ Finset.range q, ‖D n j‖^2) atTop
        (𝓝 (∑ j ∈ Finset.range q, ‖G j‖^2)) :=
      chain_sum_limit q (fun n j => ‖D n j‖^2) (fun j => ‖G j‖^2)
        (fun j => (hlim j).norm.pow 2)
    unfold size
    exact le_of_tendsto hs (Eventually.of_forall fun n => (h n).2)

end Chain

end TwistBand
