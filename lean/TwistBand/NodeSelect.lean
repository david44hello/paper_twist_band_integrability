-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodeExpansion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
def node_constant (M N S : ℝ) :=
  2 * multiplier M * (S + 16*M*N + N*(S + 16*S + 32*(M+M^3))) + 1

theorem choose_nodes (hM : 1 ≤ M) {N S : ℝ} (hN : 1 ≤ N) (hS : 1 ≤ S) :
    let P := node_constant M N S
    1 ≤ P ∧ ∀ ε : ℝ, 0 < ε → P^2*ε ≤ 1 →
      multiplier M * (S*ε + M*N*(4*P*ε)^2 +
        N * (S*ε + 4*S*ε*(4*P*ε) + 2*(M+M^3)*(4*P*ε)^2)) ≤ P*ε/2 := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hmult : 0 ≤ multiplier M := by
    unfold multiplier
    positivity
  let K := S + 16*M*N + N*(S + 16*S + 32*(M+M^3))
  let P := 2 * multiplier M * K + 1
  have hK : 0 ≤ K := by
    unfold K
    positivity
  have hP : 1 ≤ P := by
    unfold P
    exact le_add_of_nonneg_left (by positivity)
  change 1 ≤ P ∧ ∀ ε : ℝ, 0 < ε → P^2*ε ≤ 1 →
      multiplier M * (S*ε + M*N*(4*P*ε)^2 +
        N * (S*ε + 4*S*ε*(4*P*ε) + 2*(M+M^3)*(4*P*ε)^2)) ≤ P*ε/2
  refine ⟨hP, ?_⟩
  intro ε hε hsmall
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hP2 : P ≤ P^2 := by
    rw [sq]
    exact le_mul_of_one_le_right hP0 hP
  have hPe : P*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hP2 hε.le).trans hsmall
  have hsq : (4*P*ε)^2 ≤ 16*ε := by
    calc
      (4*P*ε)^2 = 16*ε*(P^2*ε) := by ring
      _ ≤ 16*ε := mul_le_of_le_one_right (by positivity) hsmall
  have hcross : 4*S*ε*(4*P*ε) ≤ 16*S*ε := by
    calc
      4*S*ε*(4*P*ε) = 16*S*ε*(P*ε) := by ring
      _ ≤ 16*S*ε := mul_le_of_le_one_right (by positivity) hPe
  calc
    multiplier M * (S*ε + M*N*(4*P*ε)^2 +
        N * (S*ε + 4*S*ε*(4*P*ε) + 2*(M+M^3)*(4*P*ε)^2))
        ≤ multiplier M * (S*ε + M*N*(16*ε) +
          N * (S*ε + 16*S*ε + 2*(M+M^3)*(16*ε))) := by
      apply mul_le_mul_of_nonneg_left _ hmult
      apply add_le_add
      · exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hsq (by positivity))
      · apply mul_le_mul_of_nonneg_left _ hN0
        exact add_le_add (add_le_add le_rfl hcross)
          (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ = multiplier M * K * ε := by
      unfold K
      ring
    _ ≤ multiplier M * K * ε + ε/2 :=
      le_add_of_nonneg_right (by positivity)
    _ = P*ε/2 := by
      unfold P
      ring

end Node

end TwistBand
