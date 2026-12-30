-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Cocycle
public import TwistBand.Converse

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

private theorem extend_sums {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (T : X ≃ₜ X) (minimal : ∀ x : X, Dense (Set.range fun n : ℤ => (T ^ n) x))
    (φ : X → ℝ) (hc : Continuous φ) (P : ℕ → X → ℝ) (hP : ∀ n, Continuous (P n))
    (hb : ∃ C : ℝ, ∀ n x, |P n x| ≤ C)
    (h₀ : ∀ x, P 0 x = 0)
    (hL : ∀ n x, P (n + 1) x = φ x + P n (T x))
    (hR : ∀ n x, P (n + 1) x = P n x + φ ((T ^ n) x)) :
    ∃ B : X → ℝ, Continuous B ∧ ∀ x, B (T x) = B x - φ x := by
  let S : ℤ → X → ℝ
    | .ofNat n => P n
    | .negSucc n => fun x => -P (n+1) ((T^(n+1)).symm x)
  apply transfer_of_bounded_sums T minimal φ hc S
  · rintro (n|n)
    · exact hP n
    · exact ((hP (n+1)).comp (T^(n+1)).symm.continuous).neg
  · obtain ⟨C,hC⟩ := hb
    refine ⟨C,?_⟩
    rintro (n|n) x
    · exact hC n x
    · dsimp [S]
      rw [abs_neg]
      apply hC
  · rintro (n|n) x
    · exact hL n x
    · have hcancel : (T^(n+1)).symm (T x) = (T^n).symm x := by
        apply (T^(n+1)).injective
        rw [Homeomorph.apply_symm_apply, pow_succ']
        change T x = T ((T^n) ((T^n).symm x))
        rw [Homeomorph.apply_symm_apply]
      have hleft : S (Int.negSucc n + 1) x = -P n ((T^n).symm x) := by
        cases n with
        | zero => change P 0 x = -P 0 _; simp [h₀]
        | succ n => rfl
      rw [hleft]
      change _ = φ x + -P (n+1) ((T^(n+1)).symm (T x))
      rw [hcancel,hR,Homeomorph.apply_symm_apply]
      ring

theorem periodic_transfer (α : ℝ) (hi : Irrational (α/period)) (φ : ℝ → ℝ)
    (hc : Continuous φ) (hp : Function.Periodic φ period)
    (hs : ∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |∑ j ∈ Finset.range n, φ (x+j*α)| ≤ C) :
    ∃ B : ℝ → ℝ, Continuous B ∧ Function.Periodic B period ∧ ∀ x, B (x+α) = B x - φ x := by
  letI : Fact (0 < period) := ⟨period_pos⟩
  let a : AddCircle period := α
  let T := Homeomorph.addRight a
  have hpow (n : ℕ) (x : AddCircle period) : (T^n) x = x + n • a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',succ_nsmul,← add_assoc,← ih]
      rfl
  have hmin (x : AddCircle period) : Dense (range fun n : ℤ => (T^n) x) := by
    have hdZ : DenseRange (fun n : ℤ => n • a) :=
      AddCircle.denseRange_zsmul_coe_iff.mpr hi
    have hdN := (denseRange_zsmul_iff_nsmul (x := a)).mp hdZ
    have hd : DenseRange (fun n : ℕ => x + n • a) :=
      (Homeomorph.addLeft x).surjective.denseRange.comp hdN (Homeomorph.addLeft x).continuous
    apply hd.mono
    rintro _ ⟨n,rfl⟩
    exact ⟨(n : ℤ), by change (T^(n : ℤ)) x = x + n • a; rw [zpow_natCast, hpow]⟩
  have hcont : Continuous hp.lift := by
    apply (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples period)).continuous_iff.mpr
    exact hc
  let P := fun (n : ℕ) (x : AddCircle period) => ∑ j ∈ Finset.range n, hp.lift ((T^j) x)
  have hP (n : ℕ) : Continuous (P n) :=
    continuous_finsetSum _ (fun j _ => hcont.comp (T^j).continuous)
  have hb : ∃ C, ∀ n x, |P n x| ≤ C := by
    obtain ⟨C,hC⟩ := hs
    refine ⟨C,?_⟩
    intro n x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    change |P n (y : AddCircle period)| ≤ C
    have he (j : ℕ) : hp.lift ((T^j) (y : AddCircle period)) = φ (y+j*α) := by
      rw [hpow]
      change hp.lift ((y : AddCircle period) + j • (α : AddCircle period)) = _
      rw [← AddCircle.coe_nsmul period, ← AddCircle.coe_add, hp.lift_coe, nsmul_eq_mul]
    simpa only [P, he] using hC n y
  have hL (n : ℕ) (x : AddCircle period) : P (n+1) x = hp.lift x + P n (T x) := by
    unfold P
    rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero,Homeomorph.one_apply]
    congr 1
  obtain ⟨B,hB,he⟩ := extend_sums T hmin hp.lift hcont P hP hb
    (fun x => by simp [P]) hL (fun n x => Finset.sum_range_succ _ _)
  refine ⟨fun x : ℝ => B (x : AddCircle period), hB.comp (by fun_prop), ?_, ?_⟩
  · intro x
    simp
  · intro x
    change B ((x + α : ℝ) : AddCircle period) = B (x : AddCircle period) - φ x
    rw [AddCircle.coe_add]
    change B (T (x : AddCircle period)) = _
    rw [he, hp.lift_coe]

end TwistBand
