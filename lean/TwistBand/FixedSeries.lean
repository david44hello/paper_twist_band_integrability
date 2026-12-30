-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TrialLimit
public import TwistBand.StepSchedule

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Fixed

private lemma iterate_near_limit {C δ b : ℝ} {x : ℕ → ℂ} {w a : ℂ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hstep : ∀ j, ‖x (j+1) - x j‖ ≤ StepSchedule.budget C δ j)
    (hx : Tendsto x atTop (𝓝 w)) (h0 : ‖x 0 - a‖ ≤ b) :
    ‖w - a‖ ≤ b + 2 * (C * δ) := by
  have hd : ∀ j, dist (x j) (x (j+1)) ≤ StepSchedule.budget C δ j := by
    intro j
    rw [dist_comm, dist_eq_norm]
    exact hstep j
  have hdist := StepSchedule.dist_limit_le hC hδ hd hx 0
  rw [StepSchedule.budget_zero, dist_comm] at hdist
  rw [← dist_eq_norm] at h0 ⊢
  calc
    dist w a ≤ dist w (x 0) + dist (x 0) a := dist_triangle _ _ _
    _ ≤ 2 * (C * δ) + b := add_le_add hdist h0
    _ = b + 2 * (C * δ) := add_comm _ _

theorem iterate_uniform {r : ℝ} (hr : 0 < r)
    (V : ℕ → Fn) (C A δ θ : ℝ) (h : StepSchedule.Smallness C A δ θ)
    (hV : ∀ j, LiftOn r (V j))
    (hc : ∀ j, ∀ z ∈ strip r, ‖V (j+1) z - V j z‖ ≤ StepSchedule.budget C δ j)
    (hd : ∀ j, ∀ z ∈ strip r, ‖deriv (V (j+1)) z - deriv (V j) z‖ ≤ StepSchedule.budget C δ j)
    (u : ℝ → ℝ) (b : ℝ) (h0 : near u r b (V 0)) :
    ∃ W : Fn, LiftOn (r/2) W ∧ near u (r/2) (b+2*(C*δ)) W ∧
      ∀ z ∈ strip (r/2), Tendsto (fun j => V j z) atTop (𝓝 (W z)) ∧
      Tendsto (fun j => deriv (V j) z) atTop (𝓝 (deriv W z)) := by
  obtain ⟨W, hW, hlim⟩ :=
    trial_limit hr hV (C * δ) (mul_nonneg h.coeff h.initial) hc hd
  refine ⟨W, hW, ?_, hlim⟩
  intro z hz
  have hzr : z ∈ strip r := by
    change |z.im| ≤ r / 2 at hz
    change |z.im| ≤ r
    exact hz.trans (half_lt_self hr).le
  obtain ⟨hv, hdv⟩ := hlim z hz
  obtain ⟨hv₀, hd₀⟩ := h0 z hzr
  constructor
  · exact iterate_near_limit (x := fun j => V j z)
      h.coeff h.initial (fun j => hc j z hzr) hv hv₀
  · exact iterate_near_limit (x := fun j => deriv (V j) z)
      h.coeff h.initial (fun j => hd j z hzr) hdv hd₀

end TwistBand
