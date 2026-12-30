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
theorem rescale_seeds {u : ℝ → ℝ} {δ ε : ℝ} (he : 0 < e)
    (hh : ∀ᶠ S in 𝓝[>] (0:ℝ), ∃ V A R : Trial,
      Joint.close u α (S*Real.sqrt e/16) ((S*Real.sqrt e)^2/16) δ V ∧
      Joint.Errors L α (S*Real.sqrt e/16) ((S*Real.sqrt e)^2/16) (S*Real.sqrt e) ε V A R) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ V A R : Trial, Joint.close u α (s/16) (s^2/16) δ V ∧
      Joint.Errors L α (s/16) (s^2/16) s ε V A R := by
  have hr : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  have hscale : Tendsto (fun s : ℝ => s / Real.sqrt e)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using hid.div_const (Real.sqrt e)
    · have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
      exact hp.mono fun s hs => div_pos hs hr
  filter_upwards [hscale.eventually hh] with s hs
  simpa only [div_mul_cancel₀ _ hr.ne'] using hs

end Origin

end TwistBand
