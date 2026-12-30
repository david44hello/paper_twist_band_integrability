-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PathReturn
public import TwistBand.PathOrbit
public import TwistBand.PathBound
public import TwistBand.PathIterate
public import TwistBand.PathOffsetDelta
public import TwistBand.PathPeriodicD

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Node
open Chain Division
variable {F : Plane → Plane} {U : Set Plane} {Ω : Set ComplexPlane} {p : Problem} {r d M b c u : ℝ} {D : Vec} {y : ℂ}

private lemma return_displacement {q : ℕ} (hq : 0 < q) (i : ℤ) :
    (q : ℝ) * Disk.center q i = i • period := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [zsmul_eq_mul]
  simp only [Disk.center, Int.cast_natCast, period]
  field_simp [hq0] <;> ring

theorem eqn_real {W : ℂ → Vec} (h : Paths p Ω r u W)
    (hf : ∀ y ∈ openStrip r, ∀ j ≤ p.q, p.nodes y (W y) j =
      p.V ((y+j*(p.t:ℂ))+correction p W (y+j*(p.t:ℂ))))
    (ht : ∀ y ∈ openStrip r, W (y+p.t) = rotate p.q (W y))
    (hv : ∀ z : ℂ, p.V (z+period) = p.V z + period)
    (hp : ∀ y ∈ openStrip r, W (y+period) = W y)
    (hc : ∀ x : ℝ, p.closes x (W x))
    (hi : ∃ i : ℤ, IsCoprime i (p.q:ℤ) ∧ p.t = Disk.center p.q i) (x : ℝ) :
    let V := fun z => p.V (z+correction p W z)
    L₁ p.L (V x) (V (x+p.t)) + L₂ p.L (V (x-p.t)) (V x) = 0 := by
  let V : ℝ → ℂ := fun z => p.V ((z : ℂ) + correction p W z)
  have mem (z : ℝ) : (z : ℂ) ∈ openStrip r := by
    simpa [openStrip] using h.hr
  have node (z : ℝ) (j : ℕ) (hj : j ≤ p.q) :
      p.nodes z (W z) j = V (z + j * p.t) := by
    simpa only [V, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast] using hf (z : ℂ) (mem z) j hj
  have liftV (z : ℝ) : V (z + period) = V z + (period : ℂ) := by
    have hw : correction p W ((z : ℂ) + period) = correction p W z := by
      unfold correction
      rw [hp (z : ℂ) (mem z)]
    dsimp only [V]
    rw [Complex.ofReal_add, hw, add_right_comm (z : ℂ) (period : ℂ), hv]
  have per : Function.Periodic (fun z : ℝ => V z - (z : ℂ)) period := by
    intro z
    change V (z + period) - ((z + period : ℝ) : ℂ) = V z - (z : ℂ)
    rw [liftV, Complex.ofReal_add]
    ring
  obtain ⟨i, _, hit⟩ := hi
  have hqt : (p.q : ℝ) * p.t = i • period := by
    rw [hit]
    exact return_displacement h.hq i
  have shift (z : ℝ) :
      V (z + p.q * p.t) = V z + p.q * (p.t : ℂ) := by
    have hs := per.zsmul i z
    change V (z + i • period) - ((z + i • period : ℝ) : ℂ) =
      V z - (z : ℂ) at hs
    rw [← hqt] at hs
    rw [sub_eq_iff_eq_add.mp hs, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  let a : ℝ := x - p.q * p.t
  have ha : a + p.q * p.t = x := sub_add_cancel _ _
  have hnq : p.nodes a (W a) p.q = V x := by
    rw [node a p.q le_rfl, ha]
  have hnprev : p.nodes a (W a) (p.q - 1) = V (x - p.t) := by
    rw [node a (p.q - 1) (Nat.sub_le _ _),
      Nat.cast_sub (show 1 ≤ p.q from h.hq), Nat.cast_one,
      sub_mul, one_mul, ← add_sub_assoc, ha]
  have hn1 : p.nodes a (W a) 1 + p.q * (p.t : ℂ) = V (x + p.t) := by
    rw [node a 1 h.hq, Nat.cast_one, one_mul, ← shift,
      add_right_comm a p.t, ha]
  have hclose := hc a
  unfold Problem.closes at hclose
  rw [hn1, hnq, hnprev] at hclose
  simpa only [V, Complex.ofReal_add, Complex.ofReal_sub] using hclose

end Node

end TwistBand
