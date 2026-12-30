-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathReturn
public import TwistBand.PathOrbit
public import TwistBand.PathBound
public import TwistBand.PathIterate
public import TwistBand.PathOffsetDelta
public import TwistBand.PathPeriodicD

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

open Joint RowLoss in
theorem rows_delta {W : ℂ → Vec} (h : Paths p Ω r u W)
    (hr : 0 < b) (hb : b < r) (hper : ∀ y ∈ openStrip r, W (y+period) = W y)
    (hD : ∀ y ∈ openStrip r, Phase.delta p.t (correction p W) y = W y 0)
    (hi : ∀ y ∈ openStrip r, ∀ j < p.q, W (y+j*(p.t:ℂ)) 0 = W y j) :
    rowBound 2 (Phase.delta p.t (correction p W)) b u := by
  classical
  have hsub : strip b ⊆ openStrip r := by
    intro z hz
    change |z.im| ≤ b at hz
    change |z.im| < r
    exact lt_of_le_of_lt hz hb
  let f : Fn := localize b (fun z => W z 0)
  have hloc (z : ℂ) : f z = if z ∈ strip b then W z 0 else 0 := by
    by_cases hz : |z.im| ≤ b <;>
      simp [f, localize, strip, Set.indicator, hz]
  have hf (z : ℂ) (hz : z ∈ strip b) : f z = W z 0 := by
    rw [hloc, if_pos hz]
  have hc : ContinuousOn f (strip b) := by
    have hc₀ : ContinuousOn (fun z => W z 0) (strip b) := by
      intro z hz
      exact (h.analytic 0 z (hsub hz)).continuousAt.continuousWithinAt
    exact hc₀.congr (fun z hz => hf z hz)
  have hp : Function.Periodic f (period : ℂ) := by
    intro z
    have hm : z + (period : ℂ) ∈ strip b ↔ z ∈ strip b := by
      simp [strip]
    by_cases hz : z ∈ strip b
    · rw [hf _ (hm.mpr hz), hf _ hz, hper z (hsub hz)]
    · rw [hloc, hloc, if_neg (mt hm.mp hz), if_neg hz]
  have ha : ∀ z ∈ strip b,
      ∑ j ∈ Finset.range p.q, ‖f (z+j*(p.t:ℂ))‖^2 ≤ p.q*u^2 := by
    intro z hz
    calc
      _ = ∑ j ∈ Finset.range p.q, ‖W z j‖^2 := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hzj : z + j*(p.t:ℂ) ∈ strip b := by
          simpa [strip, Complex.add_im, Complex.mul_im] using hz
        rw [hf _ hzj, hi z (hsub hz) j (Finset.mem_range.mp hj)]
      _ ≤ _ := (h.good z (hsub hz)).2.1
  intro v hv
  have havg : rowPower 2 f v ≤ u^2 :=
    Sample.average_over_cycle h.hq p.t u hc hp hv ha
  have hline (x : ℝ) :
      Phase.delta p.t (correction p W) ((x:ℂ)+(v:ℂ)*Complex.I) =
        f ((x:ℂ)+(v:ℂ)*Complex.I) := by
    have hz : (x:ℂ) + (v:ℂ)*Complex.I ∈ strip b := by
      simpa [strip, Complex.add_im, Complex.mul_im] using hv
    exact (hD _ (hsub hz)).trans (hf _ hz).symm
  have heq : rowPower 2 (Phase.delta p.t (correction p W)) v =
      rowPower 2 f v := by
    simp only [rowPower, hline]
  exact heq.le.trans havg

end Node

end TwistBand
