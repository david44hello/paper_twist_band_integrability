-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Ladders
public import TwistBand.JointClose
public import TwistBand.JointRestrict

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint
open Division
open scoped ComplexConjugate

private lemma scale_close_mono {u : ℝ → ℝ} {α r d a b : ℝ} {V : Trial}
    (hc : close u α r d a V) (hab : a ≤ b) :
    close u α r d b V := by
  intro z hz
  obtain ⟨hv, hs⟩ := hc z hz
  exact ⟨hv.trans hab, hs.trans hab⟩

private lemma scale_width_succ_le (n : ℕ) :
    width (n+1) ≤ width n := by
  unfold width
  rw [pow_succ]
  have hp : 0 ≤ (1/2:ℝ)^n := by positivity
  linarith only [hp]

theorem scale_stages {L : ComplexPlane → ℂ} {α δ s : ℝ} {u : ℝ → ℝ}
    (hd : 0 < δ) (hs : 0 < s) (k l : ℕ) (hkl : k ≤ l)
    (hinit : ∃ V A R, close u α (width k*s) (width k*s^2) (δ/4) V ∧
       Errors L α (width k*s) (width k*s^2) s (tol k) V A R)
    (hstep : ∀ n : ℕ, k ≤ n → n < l → ∀ V A R,
       close u α (width n*s) (width n*s^2) δ V →
       Errors L α (width n*s) (width n*s^2) s (tol n) V A R →
       ∃ W X Y, change α (width (n+1)*s) (width (n+1)*s^2) ((δ/8)*(1/2:ℝ)^n) V W ∧
          Errors L α (width (n+1)*s) (width (n+1)*s^2) s (tol (n+1)) W X Y) :
    ∃ V A R, close u α (width l*s) (width l*s^2) (δ/2) V ∧
       Errors L α (width l*s) (width l*s^2) s (tol l) V A R := by
  let a : ℕ → ℝ := fun n => δ/2 - (δ/4)*(1/2:ℝ)^n
  have ha : ∀ n : ℕ, a n ≤ δ/2 := by
    intro n
    dsimp only [a]
    exact sub_le_self _ (by positivity)
  have hbase : δ/4 ≤ a k := by
    have hp : (1/2:ℝ)^k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hm : δ/4 * (1/2:ℝ)^k ≤ δ/4 * 1 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    dsimp only [a]
    linarith only [hm]
  have hadd : ∀ n : ℕ, a n + (δ/8)*(1/2:ℝ)^n = a (n+1) := by
    intro n
    dsimp only [a]
    rw [pow_succ]
    ring
  have stages : ∀ n : ℕ, k ≤ n → n ≤ l →
      ∃ V A R, close u α (width n*s) (width n*s^2) (a n) V ∧
        Errors L α (width n*s) (width n*s^2) s (tol n) V A R := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨V, A, R, hc, he⟩ := hinit
      exact ⟨V, A, R, scale_close_mono hc hbase, he⟩
    | succ n hkn ih =>
      intro hnl
      obtain ⟨V, A, R, hc, he⟩ := ih ((Nat.le_succ n).trans hnl)
      have had : a n ≤ δ :=
        (ha n).trans (by linarith only [hd])
      obtain ⟨W, X, Y, hchange, herr⟩ :=
        hstep n hkn hnl V A R (scale_close_mono hc had) he
      have hw := scale_width_succ_le n
      have hr : width (n+1)*s ≤ width n*s :=
        mul_le_mul_of_nonneg_right hw hs.le
      have hd' : width (n+1)*s^2 ≤ width n*s^2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg s)
      have hc' := under_change hr hd' hc hchange
      rw [hadd n] at hc'
      exact ⟨W, X, Y, hc', herr⟩
  obtain ⟨V, A, R, hc, he⟩ := stages l hkl le_rfl
  exact ⟨V, A, R, scale_close_mono hc (ha l), he⟩

end Joint

end TwistBand
