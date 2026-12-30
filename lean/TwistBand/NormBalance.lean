-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Normalize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Normalize
open Division Spectral Joint
open scoped ComplexConjugate
variable {α r d D M b v : ℝ} {a A H : Trial} {t : ℂ}
theorem equilibrium (hM : 1 ≤ M) (hh : good α r d M a)
    (z : ComplexPlane) (hz : z ∈ closedBox α r d) :
    A z.1 z.2 + a z.1 z.2 * adjust a A H z.1 z.2 = H z.1 z.2 + constant a A H z.2 := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hpos : 0 < (a z.1 z.2).re :=
    lt_of_lt_of_le (inv_pos.mpr hMpos) (hh z hz).1
  have hne : a z.1 z.2 ≠ 0 := by
    intro he
    rw [he] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  change sectionAt A z.2 z.1 + sectionAt a z.2 z.1 *
      Phase.divisionTarget (sectionAt a z.2) (sectionAt A z.2) (sectionAt H z.2) z.1 =
    sectionAt H z.2 z.1 +
      Phase.divisionConstant (sectionAt a z.2) (sectionAt A z.2) (sectionAt H z.2)
  apply Phase.quotient_balance
  exact hne

end Normalize

end TwistBand
