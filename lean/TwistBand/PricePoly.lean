-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InteriorCosts

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Tilt.Price
open Division Spectral
open scoped ComplexConjugate
open Joint
variable {f g : ℝ → ℝ} {p q N : ℕ} {P M e h u δ s a v b x y k g' z Y : ℝ}
theorem algebra :
    controlled (fun P => P) ∧
    (∀ M : ℝ, 0 ≤ M → controlled (fun _ => M)) ∧
    (∀ f g : ℝ → ℝ, controlled f → controlled g → controlled (fun P => f P+g P)) ∧
    (∀ f g : ℝ → ℝ, controlled f → controlled g → controlled (fun P => f P*g P)) ∧
    (∀ f : ℝ → ℝ, controlled f → ∀ k : ℕ, controlled (fun P => f P ^ k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    intro P hP
    exact ⟨le_trans (by norm_num : (0 : ℝ) ≤ 2) hP, (pow_one P).symm.le⟩
  · intro M hM
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    intro P hP
    exact ⟨hM, hn.le.trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP n)⟩
  · intro f g hf hg
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨max m n + 1, ?_⟩
    intro P hP
    obtain ⟨hf0, hfP⟩ := hm P hP
    obtain ⟨hg0, hgP⟩ := hn P hP
    have hP1 : 1 ≤ P := le_trans (by norm_num : (1 : ℝ) ≤ 2) hP
    have hP0 : 0 ≤ P := zero_le_one.trans hP1
    refine ⟨add_nonneg hf0 hg0, ?_⟩
    calc
      f P + g P ≤ P ^ max m n + P ^ max m n :=
        add_le_add
          (hfP.trans (pow_le_pow_right₀ hP1 (le_max_left m n)))
          (hgP.trans (pow_le_pow_right₀ hP1 (le_max_right m n)))
      _ = P ^ max m n * 2 := (mul_two _).symm
      _ ≤ P ^ max m n * P :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hP0 _)
      _ = P ^ (max m n + 1) := (pow_succ P (max m n)).symm
  · intro f g hf hg
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨m + n, ?_⟩
    intro P hP
    obtain ⟨hf0, hfP⟩ := hm P hP
    obtain ⟨hg0, hgP⟩ := hn P hP
    refine ⟨mul_nonneg hf0 hg0, ?_⟩
    calc
      f P * g P ≤ P ^ m * P ^ n :=
        mul_le_mul hfP hgP hg0 (hf0.trans hfP)
      _ = P ^ (m + n) := (pow_add P m n).symm
  · intro f hf k
    obtain ⟨m, hm⟩ := hf
    refine ⟨m * k, ?_⟩
    intro P hP
    obtain ⟨hf0, hfP⟩ := hm P hP
    refine ⟨pow_nonneg hf0 k, ?_⟩
    calc
      f P ^ k ≤ (P ^ m) ^ k := pow_le_pow_left₀ hf0 hfP k
      _ = P ^ (m * k) := (pow_mul P m k).symm

end Tilt.Price

end TwistBand
