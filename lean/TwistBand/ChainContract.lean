-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ChainLine
public import TwistBand.ChainSelf
public import TwistBand.ChainClosed
public import TwistBand.ChainIterate
public import TwistBand.ChainFix
public import TwistBand.ChainUniqueFixed
public import TwistBand.ChainDecay

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Chain

variable {q : ℕ} {r : ℝ} {U : Set ℂ} {T : ℂ → Vec → Vec}

theorem contract (h : MapData q r U T) : LipschitzHalf q r U T := by
  intro y hy D G hD hG _ hg b hb hb' hd
  apply pair_test h.count (half_pos hb).le
  exact test_line h hy hD hG hg hb hb' hd _

theorem finish (h : MapData q r U T) {W : ℂ → Vec}
    (hw : ∀ j, AnalyticOnNhd ℂ (fun y => W y j) U ∧
      TendstoUniformlyOn (fun n y => iterate T n y j) (fun y => W y j) atTop U) :
    valid q r U W ∧ ∀ y ∈ U, T y (W y) = W y ∧
      ∀ D, fixed q D → size q D r → T y D = D → D = W y := by
  have hlim (y : ℂ) (hy : y ∈ U) (j : ℕ) :
      Tendsto (fun n => iterate T n y j) atTop (𝓝 (W y j)) :=
    (hw j).2.tendsto_at hy
  have hv (y : ℂ) (hy : y ∈ U) : fixed q (W y) ∧ size q (W y) r :=
    closed_size (D:=fun n => iterate T n y) (fun n => (iterate_data h n).1 y hy) (hlim y hy)
  refine ⟨⟨hv,fun j => (hw j).1⟩,?_⟩
  intro y hy
  obtain ⟨hf,hs⟩ := hv y hy
  have hx := limit_fixed h (contract h) (iterate_data h) hy hf hs (hlim y hy)
  exact ⟨hx, fun D hD hd ht => unique_fixed h (contract h) hy hD hf hd hs ht hx⟩

end Chain

end TwistBand
