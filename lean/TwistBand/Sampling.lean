-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.SampleRational
public import TwistBand.SampleIntegral
public import TwistBand.SampleLocal
public import TwistBand.SampleMajor
public import TwistBand.SampleSum
public import TwistBand.SampleAverage

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Sample
open Division RowLoss

/-- Primitive rational orbit with arbitrary complex displacements, one per
node. The sampling radius can be reduced to fit a grid interval. -/
theorem sampling {q : ℕ} {i : ℤ} (hq : 0 < q) (hi : IsCoprime i (q:ℤ))
    {r d B v : ℝ} {f : Fn} {p : ℕ} (hp : p=1 ∨ p=2) (hd : 0 < d)
    (hs : d/4 ≤ period/q)
    (ha : AnalyticOnNhd ℂ f (strip (r+d))) (hper : Function.Periodic f (period:ℂ))
    (hb : rowBound p f (r+d) B) (hv : |v| ≤ r)
    (x : ℝ) (z : ℕ → ℂ)
    (hz : ∀ j < q, ‖z j - ((x+j*Disk.center q i:ℝ) + (v:ℂ)*Complex.I)‖ ≤ d/4) :
    (∑ j ∈ Finset.range q, ‖f (z j)‖^p)/(q:ℝ) ≤ 80*period/(d*q)*B^p := by
  let G := fun x : ℝ => 10*(‖f (x+(v:ℂ)*Complex.I)‖^p +
    ‖envelopeC f d (x+(v:ℂ)*Complex.I)‖^p)
  obtain ⟨hc,hp',h0,hint⟩ := majorant hp hd ha hper hb hv
  let I := fun x : ℝ => ∫ y in x..x+d/4, G y
  have hip : Function.Periodic I period := by
    intro x
    dsimp only [I]
    rw [add_right_comm x period (d/4), ← intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_congr (fun y _ => hp' y)
  have hpoint (x : ℝ) (w : ℂ)
      (hw : ‖w - (x+(v:ℂ)*Complex.I)‖ ≤ d/2) : ‖f w‖^p ≤ G x := by
    exact local_bound hp hd ha (by simpa [strip,Complex.mul_im] using hv) hw
  have hsum : d/4 * (∑ j ∈ Finset.range q, ‖f (z j)‖^p) ≤ 20*period*B^p := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range q, I (x+j*Disk.center q i) := by
        apply Finset.sum_le_sum
        intro j hj
        exact bound_integral hd hc v hpoint _ _ (hz j (Finset.mem_range.mp hj))
      _ = ∑ j ∈ Finset.range q, I (x+j*(period/q)) := primitive_sum hq hi hip x
      _ ≤ ∫ y in (0:ℝ)..period, G y := continuous_sum hq (by positivity) hs hc hp' h0 x
      _ ≤ _ := hint
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  calc
    _ ≤ 20*period*B^p / (d/4) := (le_div_iff₀ (by positivity : 0 < d/4)).mpr
      (by rw [mul_comm]; exact hsum)
    _ = _ := by field_simp; ring

end Sample

end TwistBand
