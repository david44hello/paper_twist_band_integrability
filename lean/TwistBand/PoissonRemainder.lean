-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.PoissonKernel
public import TwistBand.PoissonCoeffSub
public import TwistBand.PoissonCombine
public import TwistBand.PoissonProject
public import TwistBand.PoissonProjectLaws
public import TwistBand.PoissonModuli

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Poisson
open Spectral Division

variable {d r v B : ℝ} {F : Fn}

theorem remainder_coeff (hd : 0 < d) (hv : |v| ≤ r)
    (ha : AnalyticOnNhd ℂ F (strip (r+d))) (hp : Function.Periodic F (period:ℂ))
    (N : ℕ) (n : ℤ) :
    coefficient (remainder d N F v) n =
      (1-(low d N n:ℂ))*coefficient (row F v) n := by
  obtain ⟨hl,hu,hm⟩ := rows_three hd hv
  have hc {z : ℝ} (hz : |z| ≤ r+d) := continuous_row_parseval ha hz
  have hs := coefficient_shift_complex
    (show 0 < r+d by linarith [abs_nonneg v]) ⟨ha,hp⟩
  have h2 := kernel_continuous (show 0 < 2*d by positivity)
  have ha' := mod_continuous hd N
  have hb' := mod_continuous hd (-(N:ℤ))
  have h₁ := (conv_laws (hc hl) (row_per hp _) ha').1
  have h₂ := (conv_laws (hc hu) (row_per hp _) hb').1
  have h₃ := (conv_laws (hc hm) (row_per hp _) h2).1
  unfold remainder
  rw [three_coeff h₁ h₂ h₃,conv_coeff (hc hl) (row_per hp _) ha',
    conv_coeff (hc hu) (row_per hp _) hb',conv_coeff (hc hm) (row_per hp _) h2,
    mod_coeff hd,mod_coeff hd,kernel_coeff (by positivity : 0 < 2*d),sub_neg_eq_add,
    hs _ hl,hs _ hu,hs _ hm]
  have he := congrArg Complex.ofReal (decomposition d v N n)
  push_cast at he ⊢
  linear_combination -(coefficient (row F 0) n) * he

theorem remainder_laws (hd : 0 < d) (hv : |v| ≤ r)
    (ha : AnalyticOnNhd ℂ F (strip (r+d))) (hp : Function.Periodic F (period:ℂ))
    (N : ℕ) : Continuous (remainder d N F v) ∧ Function.Periodic (remainder d N F v) period := by
  obtain ⟨hl,hu,hm⟩ := rows_three hd hv
  have hc {z : ℝ} (hz : |z| ≤ r+d) := continuous_row_parseval ha hz
  obtain ⟨hc1,hp1⟩ := conv_laws (hc hl) (row_per hp _) (mod_continuous hd N)
  obtain ⟨hc2,hp2⟩ := conv_laws (hc hu) (row_per hp _) (mod_continuous hd (-(N:ℤ)))
  obtain ⟨hc3,hp3⟩ := conv_laws (hc hm) (row_per hp _) (kernel_continuous (by positivity : 0 < 2*d))
  constructor
  · exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).sub
      (continuous_const.mul hc3)
  · intro x
    unfold remainder
    rw [hp1,hp2,hp3]

theorem remainder_eq (hd : 0 < d) (hv : |v| ≤ r)
    (ha : AnalyticOnNhd ℂ F (strip (r+d))) (hp : Function.Periodic F (period:ℂ))
    (N : ℕ) :
    (fun x => row F v x - row (project d N F) v x) = remainder d N F v := by
  have hvr := (rows_three hd hv).2.2
  have hc := continuous_row_parseval ha hvr
  have hs := coefficient_shift_complex (show 0 < r+d by linarith [abs_nonneg v]) ⟨ha,hp⟩
  obtain ⟨hpa,hpp⟩ := projected_laws d N F
  have hpc := continuous_row_parseval (hpa.mono (subset_univ (strip (r+d)))) hvr
  obtain ⟨hrc,hrp⟩ := remainder_laws hd hv ha hp N
  apply eq_of_coefficients (fun x => row F v x - row (project d N F) v x) _ (hc.sub hpc) hrc _ hrp
  · intro n
    rw [difference_coeff hc hpc,remainder_coeff hd hv ha hp,
      projected_coeff hd (fun k => (truncation hd N k).2.2.2) hs hvr]
    ring
  · intro x
    simp only [row_per hp v x,row_per hpp v x]

end Poisson

end TwistBand
