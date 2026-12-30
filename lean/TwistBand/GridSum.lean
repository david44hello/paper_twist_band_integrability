-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.GridGroup
public import TwistBand.GridGap
public import TwistBand.GridRecip
public import TwistBand.GridZero

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Disk
open Divisors

variable {α d η : ℝ} {K Q : ℕ} {t : ℂ}

private theorem grid_chord (hq : 0 < Q) (hk : K ≤ Q)
    (ht : ‖t-(α:ℂ)‖ ≤ width Q) {n : ℤ} (hr : retained K Q n) :
    |phase t.re n| ≤ 8 * ‖delta n t‖ := by
  have him : |t.im| ≤ width Q := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (t - (α:ℂ))).trans ht
  have hn : n.natAbs ≤ 2 * Q * Q := hr.2.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 2 hk))
  have hn' : |(n:ℝ)| ≤ 2 * (Q:ℝ) * Q := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hn
  have h : |(n:ℝ)*t.im| ≤ 1 := by
    rw [abs_mul]
    refine (mul_le_mul hn' him (abs_nonneg _) (by positivity)).trans ?_
    unfold width
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 10*(Q:ℝ)^2)]
    nlinarith [sq_nonneg (Q:ℝ)]
  exact le_trans (le_max_left _ |(n:ℝ)*t.im|) (chord h)

/-- Count all the modes at which an interpolation value is needed.
Both signs of the frequency are included. -/
theorem subtractions (h : Scale α Q) (hk : K ≤ Q) (hd : d ≤ width Q)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n) (hp : ∀ n ∈ J, pole α d n) :
    (J.card:ℝ) ≤ (16*K+1:ℝ)*(2*K+1) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast h.pos
  have hx : |α-α| ≤ width Q := by simp only [sub_self,abs_zero]; unfold width; positivity
  have hb (n : ℤ) (hn : n ∈ J) : |phase α n| ≤ (K:ℝ)*(1/(Q:ℝ)) := by
    obtain ⟨i,hi⟩ := hp n hn
    exact (pole_control h.pos hk hd (hr n hn) hi).1
  have hh : ((J.image (cluster Q)).card : ℝ) ≤ 16*K+1 := by
    exact_mod_cast (blocks h.pos J hr).1
  calc
    (J.card:ℝ) = ∑ _n ∈ J, (1:ℝ) := by simp
    _ ≤ ((J.image (cluster Q)).card : ℝ)*(2*K+1) := by
      apply grouped_sum
      intro s hs hc
      have sep := separated_in_cluster h hx (K:=K) s (fun n hn => hr n (hs hn)) hc
      simpa using count_small s (phase α) (d:=1/(Q:ℝ)) (R:=(K:ℝ))
        (by positivity) (by positivity) (fun n hn => hb n (hs hn)) sep
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

/-- Sum the reciprocal squares after grouping nearby indices. -/
theorem sum_with_gap (h : Scale α Q) (hk : K ≤ Q) (hη : 0 < η) (he : η ≤ 1)
    (ht : ‖t-(α:ℂ)‖ ≤ width Q) (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    (hg : ∀ n ∈ J, η/(4*Q:ℝ) ≤ |phase t.re n|) :
    (∑ n ∈ J, (‖delta n t‖^2)⁻¹) ≤ (16*K+1:ℝ)*(64*Q/η)^2 := by
  have hx : |t.re-α| ≤ width Q := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (t-(α:ℂ))).trans ht
  have hh : ((J.image (cluster Q)).card : ℝ) ≤ 16*K+1 := by
    exact_mod_cast (blocks h.pos J hr).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  apply grouped_sum
  intro s hs hc
  have sep := separated_in_cluster h hx (K:=K) s (fun n hn => hr n (hs hn)) hc
  exact separated_reciprocals h.pos hη he s (fun n hn => hg n (hs hn)) sep
    (fun n hn => grid_chord h.pos hk ht (hr n (hs hn)))

theorem excluded_sum (h : Scale α Q) (hk : K ≤ Q) (hd : d ≤ width Q)
    (hη : 0 < η) (he : η ≤ 1) (ht : ‖t-(α:ℂ)‖ ≤ d-η/(Q:ℝ)^2)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n) (hp : ∀ n ∈ J, ¬pole α d n) :
    (∑ n ∈ J, (‖delta n t‖^2)⁻¹) ≤ (16*K+1:ℝ)*(64*Q/η)^2 := by
  have ht' := ht.trans ((sub_le_self d (by positivity : 0 ≤ η/(Q:ℝ)^2)).trans hd)
  exact sum_with_gap h hk hη he ht' J hr
    fun n hn => all_free h hd (hr n hn).1 hη he ht (hp n hn)

/-- The first division is tested on the nonzero grid residues at a rational
of denominator q. The arithmetic bound does not require a reduced fraction. -/
theorem rational_sum (h : Scale α Q) (hk : K ≤ Q) (hK : 1 ≤ K)
    {q : ℕ} {i : ℤ} (hq : 0 < q) (hq' : q ≤ 2*K*Q)
    (ht : |center q i - α| ≤ width Q)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n) (hp : ∀ n ∈ J, delta n (center q i) ≠ 0) :
    (∑ n ∈ J, (‖delta n (center q i)‖^2)⁻¹) ≤
      (16*K+1:ℝ)*(64*Q/((K:ℝ)⁻¹))^2 := by
  have hkr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast h.pos
  have ht' : ‖(center q i:ℂ)-(α:ℂ)‖ ≤ width Q := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ht
  refine sum_with_gap h hk (by positivity) (inv_le_one_of_one_le₀ hkr) ht' J hr ?_
  intro n hn
  have hh := rational_nonzero (q:=q) (i:=i) hq (rational_phase_ne (hp n hn))
  rw [Complex.ofReal_re]
  have hqk : (q:ℝ) ≤ 2*K*Q := by exact_mod_cast hq'
  apply le_trans _ hh
  rw [← one_div, div_div]
  exact one_div_le_one_div_of_le hqr (by nlinarith)

end Disk

end TwistBand
