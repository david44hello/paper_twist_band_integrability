-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Testing

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Testing
open Projected Spectral Disk Division
variable {n : ℤ} {t I : ℂ} {H G X Y E : Fn} {α η b : ℝ} {K Q q : ℕ}
theorem resonant (h : Equations t n I H G X Y E)
    (hz : m n t = 0) (hm : HasDerivAt (m n) (Complex.I*n) t) (hn : n ≠ 0) :
    H t - G t - X t = deriv Y t / (Complex.I*n) := by
  have hl := hm.mul (h.hH.hasDerivAt.sub h.hG.hasDerivAt)
  have hr :=
    (((hm.mul h.hX.hasDerivAt).add h.hY.hasDerivAt).add_const I).sub (h.jet hz)
  have heq : (m n * (H - G)) =ᶠ[𝓝 t]
      ((fun z : ℂ => m n z * X z + Y z + I) - E) :=
    h.localEq
  have he := hl.unique (hr.congr_of_eventuallyEq heq)
  simp [hz] at he
  have hne : Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
  apply (eq_div_iff hne).2
  rw [mul_comm, mul_sub, he, add_sub_cancel_left]

end Testing

end TwistBand
