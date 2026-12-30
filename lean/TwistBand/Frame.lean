-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Definitions

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

theorem frame_shear {a b c d k K r R : ℝ} (hk : 0 < k) (hK : 0 < K)
    (hdet : a*d - b*c = 1) (h1 : a*k+b*r=K) (h2 : c*k+d*r=R) :
    ∀ u v : ℝ,
      a*(k*u)+b*(r*u+v/k) = K*(u+b/(k*K)*v) ∧
      c*(k*u)+d*(r*u+v/k) = R*(u+b/(k*K)*v)+v/K := by
  have hdk : d*K - b*R = k := by
    rw [← h1, ← h2]
    linear_combination k * hdet
  have hd : d = (k + b*R) / K := by
    apply (eq_div_iff hK.ne').2
    linear_combination hdk
  intro u v
  constructor
  · calc
      a*(k*u)+b*(r*u+v/k) = (a*k+b*r)*u + b*(v/k) := by ring
      _ = K*(u+b/(k*K)*v) := by
        rw [h1]
        field_simp [hk.ne', hK.ne'] <;> ring
  · calc
      c*(k*u)+d*(r*u+v/k) = (c*k+d*r)*u + d*(v/k) := by ring
      _ = R*(u+b/(k*K)*v)+v/K := by
        rw [h2, hd]
        field_simp [hk.ne', hK.ne'] <;> ring

theorem secant_curvature {k u v l p p' g : ℝ} (hk : k ≠ 0) (hu : u ≠ 0)
    (hl : l = k*u) (he : p' - p = k*g*u + v/k) :
    v/u^2 = k^3 * ((p' - p - l*g) / l^2) := by
  rw [hl, he]
  field_simp [hk, hu] <;> ring

end TwistBand
