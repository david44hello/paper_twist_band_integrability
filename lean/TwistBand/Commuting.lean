-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions
public import TwistBand.IrrationalShift

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand.Commuting

/-- The positive lower slope bound gives strict monotonicity.
Together with surjectivity this gives an order isomorphism of the
real line, hence a homeomorphism. -/
theorem baseConjugacy_homeomorph {f V : ℝ → ℝ} {α : ℝ}
    (hV : BaseConjugacy f α V) :
    ∃ e : ℝ ≃ₜ ℝ, (e : ℝ → ℝ) = V := by
  obtain ⟨m, M, hm, _, hbounds⟩ := hV.2.1
  have hmono : StrictMono V := by
    intro x y hxy
    have hpos : 0 < m * (y - x) := mul_pos hm (sub_pos.mpr hxy)
    exact sub_pos.mp (lt_of_lt_of_le hpos (hbounds x y hxy.le).1)
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective V ⟨hmono.injective, hV.2.2.1⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  exact ⟨e.toHomeomorph, rfl⟩

section

/-- Two base conjugacies for the same irrational step differ by
a translation of the rotation coordinate. -/
theorem exists_translation {f V W : ℝ → ℝ} {α : ℝ}
    (hV : BaseConjugacy f α V) (hW : BaseConjugacy f α W)
    (hirr : Irrational (α / period)) :
    ∃ c : ℝ, V = fun y => W (y + c) := by
  obtain ⟨v, rfl⟩ := baseConjugacy_homeomorph hV
  obtain ⟨w, rfl⟩ := baseConjugacy_homeomorph hW
  let g : ℝ → ℝ := fun y => w.symm (v y)
  have hwg (y : ℝ) : w (g y) = v y :=
    w.apply_symm_apply (v y)

  -- The lift identities give commutation with the deck translation.
  have hgPeriod (y : ℝ) : g (y + period) = g y + period := by
    apply w.injective
    calc
      w (g (y + period)) = v (y + period) := hwg _
      _ = v y + period := hV.1 y
      _ = w (g y) + period := by rw [hwg y]
      _ = w (g y + period) := (hW.1 (g y)).symm

  -- The common base successor gives commutation with translation by α.
  have hgAlpha (y : ℝ) : g (y + α) = g y + α := by
    apply w.injective
    calc
      w (g (y + α)) = v (y + α) := hwg _
      _ = f (v y) := (hV.2.2.2 y).symm
      _ = f (w (g y)) := by rw [hwg y]
      _ = w (g y + α) := hW.2.2.2 (g y)

  -- The displacement is continuous and has both periods.
  let d : ℝ → ℝ := fun y => g y - y
  have hg : Continuous g := w.symm.continuous.comp v.continuous
  have hd : Continuous d := hg.sub continuous_id
  have hdPeriodic (t : ℝ) (ht : ∀ y, g (y + t) = g y + t) :
      Function.Periodic d t := by
    intro y
    change g (y + t) - (y + t) = g y - y
    rw [ht y]
    abel
  have hdPeriod : Function.Periodic d period :=
    hdPeriodic period hgPeriod
  have hdAlpha : Function.Periodic d α :=
    hdPeriodic α hgAlpha
  have hdConst : ∀ y, d y = d 0 :=
    constant_displacement d α hd hdPeriod hdAlpha hirr

  refine ⟨d 0, ?_⟩
  funext y
  have hsub : g y - y = d 0 := hdConst y
  calc
    v y = w (g y) := (hwg y).symm
    _ = w (y + d 0) := by
      rw [sub_eq_iff_eq_add.mp hsub, add_comm (d 0) y]

/-- Analytic transfer in Theorem 1.3 once the two invariant graphs
have been identified and therefore have the same base successor. -/
theorem analytic_transfer {f V W : ℝ → ℝ} {α : ℝ}
    (hV : BaseConjugacy f α V) (hW : BaseConjugacy f α W)
    (hirr : Irrational (α / period))
    (hWan : AnalyticOnNhd ℝ W Set.univ) :
    AnalyticOnNhd ℝ V Set.univ := by
  obtain ⟨c, htrans⟩ := exists_translation hV hW hirr
  rw [htrans]
  intro y _
  have hid : AnalyticAt ℝ (fun x : ℝ => x) y := by
    apply analyticAt_id
  have hc : AnalyticAt ℝ (fun _ : ℝ => c) y := by
    apply analyticAt_const
  have hshift : AnalyticAt ℝ (fun x : ℝ => x + c) y :=
    hid.add hc
  change AnalyticAt ℝ (W ∘ (fun x : ℝ => x + c)) y
  exact AnalyticAt.comp (f := fun x : ℝ => x + c) (hWan (y + c) (Set.mem_univ _)) hshift

end

end TwistBand.Commuting
