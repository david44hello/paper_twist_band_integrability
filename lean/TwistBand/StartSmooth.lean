-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.StartMoves
public import TwistBand.StartChanges
public import TwistBand.StageInitial

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Origin
open Division Phase
open scoped ComplexConjugate
variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ} {Ω : Set ComplexPlane}
  {V A R Z : Fn} {α M B S e v : ℝ} {t : ℂ}
theorem smooth_pair {u : ℝ → ℝ} {δ : ℝ} (hm : Smoothing L u α)
    (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ S in 𝓝[>] (0:ℝ), ∃ V A R, Fixed.Pair L α S S (e^2) V A R ∧ Fixed.near u S δ V := by
  obtain ⟨b, K, _, hK, hsm⟩ := hm
  have hε : 0 < min (e^2) δ := lt_min (pow_pos he 2) hd
  have hεe : min (e^2) δ ≤ e^2 := min_le_left _ _
  have hεδ : min (e^2) δ ≤ δ := min_le_right _ _
  have hpos : ∀ᶠ S in 𝓝[>] (0 : ℝ), 0 < S :=
    self_mem_nhdsWithin
  have hsmall : ∀ᶠ S in 𝓝[>] (0 : ℝ), S < δ / K :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd hK))
  filter_upwards [hsm _ hε, hpos, hsmall] with S hs hS hSK
  obtain ⟨V, A, R, h⟩ := hs
  have hKS : K * S ≤ δ := by
    rw [mul_comm K S]
    exact ((lt_div_iff₀ hK).mp hSK).le
  have hl := cutoff_lift_laws h.cutoff
  have hLift : Fixed.LiftOn S V :=
    ⟨fun z _ => hl.1 z (mem_univ z), hl.2.1, fun z _ => h.cutoff.1 z⟩
  refine ⟨V, A, R, ⟨hLift, h.flux, h.remainder, h.means.2, h.identity, ?_, ?_⟩, ?_⟩
  · intro w hw
    calc
      rowPower 2 A w ≤ (min (e^2) δ * S^2)^2 := (h.errors w hw).1
      _ ≤ (e^2 * S^2)^2 :=
        pow_le_pow_left₀ (mul_nonneg hε.le (sq_nonneg S))
          (mul_le_mul_of_nonneg_right hεe (sq_nonneg S)) 2
      _ = (S^2 * e^2)^2 := by rw [mul_comm (e^2) (S^2)]
  · intro w hw
    rw [pow_one]
    calc
      rowPower 1 R w ≤ min (e^2) δ * S^3 := (h.errors w hw).2
      _ ≤ e^2 * S^3 := mul_le_mul_of_nonneg_right hεe (pow_nonneg hS.le 3)
      _ = S^3 * e^2 := mul_comm _ _
  · intro z hz
    exact ⟨(h.approx z hz).1.trans hKS, (h.approx z hz).2.trans hεδ⟩

end Origin

end TwistBand
