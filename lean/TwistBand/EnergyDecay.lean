-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem tame_decay {A V D R : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (ha : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ A s ∧ 0 ≤ V s ∧ 0 ≤ D s ∧ 0 ≤ R s)
    (hv : Tendsto (fun s => V s / s^4) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), D s ≤ C*s^2)
    (hf : ∀ᶠ s in 𝓝[>] (0:ℝ), A s ≤ C*V s)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t : ℝ, 0 < t →
       R s ≤ C*((2+2/t)*V s + t*D s + period*t^3)) :
    Tendsto (fun s => A s / s^4) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => R s / s^3) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hC : Tendsto (fun _ : ℝ => C) (𝓝[>] (0 : ℝ)) (𝓝 C) :=
    tendsto_const_nhds
  constructor
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha'
      filter_upwards [ha, hpos] with s hs hp
      exact ha'.trans_le (div_nonneg hs.1 (pow_nonneg hp.le 4))
    · intro b hb
      have hlim : Tendsto (fun s => C * (V s / s^4))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using hC.mul hv
      filter_upwards [hf, hpos, (tendsto_order.1 hlim).2 b hb] with s hs hp hlt
      change C * (V s / s^4) < b at hlt
      rw [← mul_div_assoc] at hlt
      exact lt_of_le_of_lt
        (div_le_div_of_nonneg_right hs (pow_nonneg hp.le 4)) hlt
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha'
      filter_upwards [ha, hpos] with s hs hp
      exact ha'.trans_le (div_nonneg hs.2.2.2 (pow_nonneg hp.le 3))
    · intro b hb
      have hcont : Continuous (fun ε : ℝ => C * (ε*C + period*ε^3)) := by
        fun_prop
      have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ),
          C * (ε*C + period*ε^3) < b / 2 := by
        apply (tendsto_order.1 (hcont.tendsto 0)).2
        simpa using half_pos hb
      obtain ⟨ε, hε, hεhalf⟩ := (hpos.and (hid.eventually hsmall)).exists
      have hεb : C * (ε*C + period*ε^3) < b :=
        hεhalf.trans (half_lt_self hb)
      have htwo : Tendsto (fun _ : ℝ => (2 : ℝ))
          (𝓝[>] (0 : ℝ)) (𝓝 2) := tendsto_const_nhds
      have hquot : Tendsto (fun _ : ℝ => 2 / ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (2 / ε)) := tendsto_const_nhds
      have hfactor : Tendsto (fun s : ℝ => 2*s + 2/ε)
          (𝓝[>] (0 : ℝ)) (𝓝 (2*0 + 2/ε)) :=
        (htwo.mul hid).add hquot
      have hk : Tendsto (fun _ : ℝ => ε*C + period*ε^3)
          (𝓝[>] (0 : ℝ)) (𝓝 (ε*C + period*ε^3)) :=
        tendsto_const_nhds
      have hbound : Tendsto
          (fun s => C * ((2*s + 2/ε) * (V s / s^4) + (ε*C + period*ε^3)))
          (𝓝[>] (0 : ℝ)) (𝓝 (C * (ε*C + period*ε^3))) := by
        simpa only [mul_zero, zero_add] using hC.mul ((hfactor.mul hv).add hk)
      filter_upwards [hpos, hd, hr, (tendsto_order.1 hbound).2 b hεb]
        with s hs hds hrs hlt
      have ht : 0 < ε*s := mul_pos hε hs
      calc
        R s / s^3 ≤
            C * ((2 + 2/(ε*s))*V s + (ε*s)*(C*s^2) + period*(ε*s)^3) / s^3 := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le 3)
          apply (hrs (ε*s) ht).trans
          apply mul_le_mul_of_nonneg_left _ hc.le
          exact add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hds ht.le)) le_rfl
        _ = C * ((2*s + 2/ε) * (V s / s^4) + (ε*C + period*ε^3)) := by
          field_simp [hs.ne', hε.ne'] <;> ring
        _ < b := hlt

end TwistBand
