-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.ProjectRow
public import TwistBand.ProjectInputConj

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Projected
open Spectral Division Joint Disk
open scoped ComplexConjugate
variable {r d v η w α b : ℝ} {N K Q : ℕ} {A : Trial} {H : Modes} {I : ℤ → ℂ} {t : ℂ}

private lemma center_neg_neg (n i : ℤ) :
    Disk.center (-n) (-i) = Disk.center n i := by
  simp only [Disk.center, Int.cast_neg, div_eq_mul_inv, inv_neg,
    neg_mul, mul_neg, neg_neg]

private lemma pole_neg_iff (n : ℤ) :
    Disk.pole α d n ↔ Disk.pole α d (-n) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    rw [center_neg_neg]
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    rw [← center_neg_neg n (-i), neg_neg]
    exact hi

theorem constant_symmetry (h : DivisionData A H I α d η K Q) {D : ℝ} (hr : 0 ≤ r) (hd : d ≤ D)
    (ha : Joint.Field α r D A) {n : ℤ} (hn : n ∈ support (K*Q))
    (hn' : -n ∈ support (K*Q)) :
    I (-n) = conj (I n) := by
  have hm := h.modes n hn
  have hm' := h.modes (-n) hn'
  by_cases hp : Disk.pole α d n
  · obtain ⟨i, hi⟩ := hp
    have hi' : |Disk.center (-n) (-i) - α| ≤ d := by
      rw [center_neg_neg]
      exact hi
    have ht : ‖(Disk.center n i : ℂ) - (α : ℂ)‖ ≤ D := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hi.trans hd
    rw [(hm'.test (-i) hi').1, center_neg_neg, (hm.test i hi).1]
    simpa only [Complex.conj_ofReal] using input_symmetry hr ha ht n
  · have hp' : ¬Disk.pole α d (-n) :=
      fun hneg => hp ((pole_neg_iff n).mpr hneg)
    rw [(hm'.free hp').1, (hm.free hp).1, map_zero]

end Projected

end TwistBand
