-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.TestRegular
public import TwistBand.TestRegularBound
public import TwistBand.TestSub
public import TwistBand.TestFree
public import TwistBand.TestSymbol
public import TwistBand.TestResonant
public import TwistBand.TestCost
public import TwistBand.TestJetSize

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Disk Projected Division

variable {Q K q : ℕ} {i : ℤ} {α η x b : ℝ} {I : ℤ → ℂ} {H G X Y E : Modes}

/-- Compare the regularized flux with a corrected one on the rational
grid, with constant independent of Q up to the explicit linear loss. -/
theorem compare_row (h : Scale α Q) (hk : K ≤ Q) (hK : 1 ≤ K)
    (hq : 0 < q) (hq' : q ≤ 2*K*Q) (ht : |center q i - α| ≤ width Q)
    (hη : 0 < η) (he : η ≤ 1) (hb : 0 ≤ b)
    (hrow : Row (center q i) Q K η x b I H G X Y E) :
    let t := (center q i : ℂ)
    ∑ n ∈ support (K*Q), ‖H n t - G n t - X n t‖^2 ≤ (penalty K Q η*b)^2 := by
  classical
  let t := (center q i:ℂ)
  let S := support (K*Q)
  let F := fun n => ‖H n t - G n t - X n t‖^2
  let p := fun n : ℤ => m n t = 0
  have first : ∑ n ∈ S.filter p, F n ≤ ((16*K+1:ℝ)*(2*K+1))*(4*Q/η*b)^2 := by
    have hc := resonant_modes h hk ht (S.filter p)
      (fun n hn => (retained_mode (Finset.mem_filter.mp hn).1).1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    calc
      _ ≤ ∑ _n ∈ S.filter p, (4*Q/η*b:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn',hz⟩ := Finset.mem_filter.mp hn
        have hne := (retained_mode hn').1.1
        have hval := resonant (hrow.eqns n hn') hz ((symbol_laws n t).2.2 hz) hne
        unfold F
        rw [hval]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (jet_size h.pos hη hb (hc.2 n hn) (hrow.hY' n hn')) 2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc.1 (sq_nonneg _)
  let T := S.filter (fun n => ¬p n)
  have second : ∑ n ∈ T, F n ≤ (16*K+1:ℝ)*(64*Q/((K:ℝ)⁻¹))^2*(2*b)^2 := by
    have hc := regular_grid h hk hK hq hq' ht T
      (fun n hn => (retained_mode (Finset.mem_filter.mp hn).1).1)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    have hh (n) (hn : n ∈ T) : ‖Y n t + I n‖ ≤ 2*b := by
      have mem := (Finset.mem_filter.mp hn).1
      exact (norm_add_le _ _).trans ((add_le_add (hrow.hY n mem) (hrow.hI n mem)).trans
        (le_of_eq (two_mul _).symm))
    refine le_trans ?_ (nonsingular_sum T (fun n => Y n t + I n) (fun n => m n t) hc hb hh)
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn',hz⟩ := Finset.mem_filter.mp hn
    unfold F
    rw [regular (hrow.eqns n hn') hz]
  change ∑ n ∈ S, F n ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S p F]
  exact (add_le_add first second).trans (compare_cost hK h.pos hη he hb)

end Testing

end TwistBand
