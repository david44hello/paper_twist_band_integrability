-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Centered
public import TwistBand.NodePos
public import TwistBand.NodeSystem
public import TwistBand.NodeAnalytic
public import TwistBand.NodeArg
public import TwistBand.UniformEdges

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem gauge_bound {q : ℕ} (hq : 0 < q) (hu : 0 ≤ u) (hs : size q D u) :
    ‖gauge q D‖ ≤ q*u ∧ ∀ j ≤ q, ‖offset q D j‖ ≤ 2*q*u := by
  have hn := hs.nodes hu
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsum : ‖total q (integrate D)‖ ≤ (q : ℝ) * (q*u) := by
    change ‖∑ j ∈ Finset.range q, integrate D j‖ ≤ (q : ℝ) * (q*u)
    calc
      _ ≤ ∑ j ∈ Finset.range q, ‖integrate D j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range q, (q : ℝ) * u :=
        Finset.sum_le_sum fun j hj => hn j (Finset.mem_range.mp hj).le
      _ = (q : ℝ) * (q*u) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg : ‖gauge q D‖ ≤ (q : ℝ) * u := by
    have hnorm : ‖(q : ℂ)‖ = (q : ℝ) := by simp
    rw [gauge, norm_div, hnorm]
    apply (div_le_iff₀ hq').2
    exact le_trans hsum (le_of_eq (mul_comm _ _))
  refine ⟨hg, ?_⟩
  intro j hj
  unfold offset
  calc
    ‖integrate D j - gauge q D‖ ≤ ‖integrate D j‖ + ‖gauge q D‖ :=
      norm_sub_le _ _
    _ ≤ (q : ℝ) * u + q*u := add_le_add (hn j hj) hg
    _ = 2*q*u := by ring

end Node

end TwistBand
