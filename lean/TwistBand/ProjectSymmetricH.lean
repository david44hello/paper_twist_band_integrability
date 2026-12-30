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

private lemma mode_delta_conj (n : ℤ) (z : ℂ) :
    delta (-n) (conj z) = conj (delta n z) := by
  have hexp (u : ℂ) : conj (Complex.exp u) = Complex.exp (conj u) := by
    rw [Complex.exp_conj]
  simp only [delta, wave, map_sub, map_one, hexp, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, Complex.ofReal_neg,
    mul_neg, neg_mul]

private lemma mode_conj_norm (z : ℂ) (a : ℝ) :
    ‖conj z - (a : ℂ)‖ = ‖z - (a : ℂ)‖ := by
  simpa only [map_sub, Complex.conj_ofReal] using
    Complex.norm_conj (z - (a : ℂ))

private lemma mode_eq_of_nonreal {f g : ℂ → ℂ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (ht : ‖t - (α : ℂ)‖ < d) (ht0 : t.im = 0)
    (he : ∀ z : ℂ, ‖z - (α : ℂ)‖ < d → z.im ≠ 0 → f z = g z) :
    f t = g t := by
  let p : ℝ → ℂ := fun x => t + (x : ℂ) * Complex.I
  have hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have hc : Continuous p := by
      unfold p
      fun_prop
    have hp0 : p 0 = t := by simp [p]
    have hlim : Tendsto p (𝓝 (0 : ℝ)) (𝓝 (p 0)) := hc.continuousAt
    rw [hp0] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have htb : t ∈ Metric.ball (α : ℂ) d := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have hball : ∀ᶠ x in 𝓝[>] (0 : ℝ), p x ∈ Metric.ball (α : ℂ) d :=
    hp (Metric.isOpen_ball.mem_nhds htb)
  have heq : (f ∘ p) =ᶠ[𝓝[>] (0 : ℝ)] (g ∘ p) := by
    filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
    have hxd : ‖p x - (α : ℂ)‖ < d := by
      rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hxpos : 0 < x := hx0
    have hxim : 0 < (p x).im := by
      simpa [p, ht0] using hxpos
    exact he (p x) hxd hxim.ne'
  exact tendsto_nhds_unique ((hf.tendsto.comp hp).congr' heq)
    (hg.tendsto.comp hp)

theorem mode_symmetry (h : DivisionData A H I α d η K Q) {D : ℝ} (hr : 0 ≤ r) (hd : d ≤ D)
    (ha : Joint.Field α r D A) {n : ℤ} (hne : n ≠ 0)
    (hn : n ∈ support (K*Q)) (hn' : -n ∈ support (K*Q))
    (hi : I (-n) = conj (I n)) (ht : ‖t-(α:ℂ)‖ < d) :
    H (-n) (conj t) = conj (H n t) := by
  have hm := h.modes n hn
  have hm' := h.modes (-n) hn'
  have hmem (z : ℂ) (hz : ‖z - (α : ℂ)‖ ≤ d) :
      z ∈ Metric.closedBall (α : ℂ) d ∧
      conj z ∈ Metric.closedBall (α : ℂ) d := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, mode_conj_norm,
      and_self] using hz
  have hregular (z : ℂ) (hz : ‖z - (α : ℂ)‖ ≤ d)
      (hδ : delta n z ≠ 0) :
      H (-n) (conj z) = conj (H n z) := by
    have hδ' : delta (-n) (conj z) ≠ 0 := by
      rw [mode_delta_conj]
      intro he
      apply hδ
      simpa using congrArg (fun u : ℂ => conj u) he
    apply mul_left_cancel₀ hδ'
    rw [hm'.eqn (conj z) (hmem z hz).2,
      input_symmetry hr ha (hz.trans hd) n, hi,
      mode_delta_conj, ← map_mul, hm.eqn z (hmem z hz).1, map_sub]
  by_cases hzero : delta n t = 0
  · obtain ⟨i, hi'⟩ := (delta_zero_iff hne t).mp hzero
    have ht0 : t.im = 0 := by
      rw [hi', Complex.ofReal_im]
    have hc : Continuous (fun z : ℂ => conj z) := continuous_star
    have hf : ContinuousAt (fun z : ℂ => H (-n) (conj z)) t :=
      (hm'.an (conj t) (hmem t ht.le).2).continuousAt.comp
        hc.continuousAt
    have hg : ContinuousAt (fun z : ℂ => conj (H n z)) t :=
      hc.continuousAt.comp
        (hm.an t (hmem t ht.le).1).continuousAt
    refine mode_eq_of_nonreal hf hg ht ht0 ?_
    intro z hz hzim
    apply hregular z hz.le
    intro hz0
    obtain ⟨j, hj⟩ := (delta_zero_iff hne z).mp hz0
    apply hzim
    rw [hj, Complex.ofReal_im]
  · exact hregular t ht.le hzero

end Projected

end TwistBand
