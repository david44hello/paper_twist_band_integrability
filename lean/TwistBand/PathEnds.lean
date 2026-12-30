-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.NodePath

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}
theorem endpoints (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (ht : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i)
    (hq : 0 < p.q) (hf : fixed p.q D) (y : ℂ) :
    p.nodes y D p.q = p.nodes y D 0 + p.q*(p.t:ℂ) := by
  obtain ⟨i, _, hi⟩ := ht
  have hper : Function.Periodic (fun z : ℂ => p.V z - z) (period : ℂ) := by
    intro z
    change p.V (z + period) - (z + period) = p.V z - z
    rw [hv]
    abel
  have hq' : (p.q : ℂ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hshift : (p.q : ℂ) * (p.t : ℂ) = i • (period : ℂ) := by
    rw [hi, Disk.center, zsmul_eq_mul]
    push_cast
    rw [mul_comm, div_mul_cancel₀ _ hq']
  have hvq (z : ℂ) : p.V (z + p.q*(p.t:ℂ)) = p.V z + p.q*(p.t:ℂ) := by
    rw [hshift]
    have he : p.V (z + i • (period : ℂ)) - (z + i • (period : ℂ)) =
        p.V z - z := hper.zsmul i z
    rw [sub_eq_iff_eq_add.mp he, ← add_assoc, sub_add_cancel]
  have hend : integrate D p.q = 0 := hf.1
  have hstart : integrate D 0 = 0 := by
    simp [integrate]
  simp only [Problem.nodes, Problem.val, Problem.arg, Problem.phase,
    hend, hstart, Nat.cast_zero, zero_mul, add_zero]
  exact hvq (y - gauge p.q D)

end Node

end TwistBand
