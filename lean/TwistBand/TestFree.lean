-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
open scoped ComplexConjugate
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}

private lemma m_real (n : ℤ) (x : ℝ) :
    m n (x : ℂ) = -conj (delta n (x : ℂ)) := by
  have hw : wave n (-(x : ℂ)) = conj (wave n (x : ℂ)) := by
    unfold wave
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg]
  rw [m, delta, hw, map_sub, map_one, neg_sub]

theorem regular_grid (h : Scale α Q) (hk : K ≤ Q) (hK : 1 ≤ K)
    {i : ℤ} (hq : 0 < q) (hq' : q ≤ 2*K*Q)
    (ht : |center q i - α| ≤ width Q)
    (J : Finset ℤ) (hr : ∀ n ∈ J, retained K Q n)
    (hp : ∀ n ∈ J, m n (center q i) ≠ 0) :
    (∑ n ∈ J, (‖m n (center q i)‖^2)⁻¹) ≤
      (16*K+1:ℝ)*(64*Q/((K:ℝ)⁻¹))^2 := by
  have hd : ∀ n ∈ J, delta n (center q i) ≠ 0 := by
    intro n hn hz
    apply hp n hn
    rw [m_real, hz, map_zero, neg_zero]
  simp only [m_real, norm_neg, Complex.norm_conj]
  apply rational_sum <;> assumption

end Testing

end TwistBand
