-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.LocalField
public import TwistBand.EulerStrip
public import TwistBand.EulerMean
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate
theorem local_field {α r d r' : ℝ} {A : Trial} (hr : r' < r) (ha : Raw α r d A) :
    Field α r' d (cut r A) ∧
      ∀ z ∈ closedBox α r d, cut r A z.1 z.2 = A z.1 z.2 := by
  have heq : ∀ y t : ℂ, |y.im| ≤ r → cut r A y t = A y t := by
    intro y t hy
    exact localize_eq (sectionAt A t) (show y ∈ strip r from hy)
  have hsub : closedBox α r' d ⊆ closedBox α r d := by
    intro z hz
    exact ⟨hz.1.trans hr.le, hz.2⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun z hz => heq z.1 z.2 hz.1⟩
  · intro z hz
    have hopen : IsOpen {w : ComplexPlane | |w.1.im| < r} :=
      isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const
    have hin : z ∈ {w : ComplexPlane | |w.1.im| < r} :=
      lt_of_le_of_lt hz.1 hr
    apply (ha.an z (hsub hz)).congr
    filter_upwards [hopen.mem_nhds hin] with w hw
    have hw' : |w.1.im| < r := hw
    have e := heq w.1 w.2 hw'.le
    first
    | exact e.symm
    | exact e
  · intro t ht y
    change localize r (sectionAt A t) (y + (period : ℂ)) =
      localize r (sectionAt A t) y
    simp only [localize, Complex.add_im, Complex.ofReal_im, add_zero]
    by_cases hy : |y.im| ≤ r
    · simp only [if_pos hy]
      exact ha.period_eq (y, t) ⟨hy, ht⟩
    · simp only [if_neg hy]
  · intro z hz
    have hy : |z.1.im| ≤ r := (hsub hz).1
    have hc : |(conj z.1).im| ≤ r := by
      simpa only [Complex.conj_im, abs_neg] using hy
    rw [heq _ _ hc, heq _ _ hy]
    exact ha.real z (hsub hz)

end Joint

end TwistBand
