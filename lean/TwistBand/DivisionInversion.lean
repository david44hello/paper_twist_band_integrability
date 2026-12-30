-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Division
public import TwistBand.SpectralTail
public import TwistBand.SeriesInversion

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Division Spectral

private lemma inversion_row_periodic {r : ℝ} {f : Fn}
    (hf : StripFunction r f) (v : ℝ) :
    Function.Periodic (row f v) period := by
  intro x
  unfold row
  rw [Complex.ofReal_add, add_right_comm]
  exact hf.2.1 _

private lemma inversion_row_continuous {r : ℝ} {f : Fn}
    (hf : StripFunction r f) (v : ℝ) (hv : |v| ≤ r) :
    Continuous (row f v) := by
  let g : ℝ → ℂ := fun x => (x : ℂ) + (v : ℂ) * Complex.I
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hmaps : MapsTo g univ (strip r) := by
    intro x _
    simpa [g, strip] using hv
  have hc : ContinuousOn (f ∘ g) univ :=
    hf.1.continuousOn.comp hg.continuousOn hmaps
  exact continuousOn_univ.mp hc

private lemma inversion_strip_bound {r : ℝ} (hr : 0 < r)
    {f : Fn} (hf : StripFunction r f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ strip r, ‖f z‖ ≤ M := by
  have hp : 0 < period := by
    unfold period
    positivity
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) period ×ˢ Icc (-r) r
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := by
    exact ⟨(0, 0), ⟨le_rfl, hp.le⟩, ⟨neg_nonpos.mpr hr.le, hr.le⟩⟩
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hmaps : MapsTo g K (strip r) := by
    intro p h
    have hv : |p.2| ≤ r := abs_le.mpr h.2
    simpa [g, strip] using hv
  have hc : ContinuousOn (f ∘ g) K :=
    hf.1.continuousOn.comp hg.continuousOn hmaps
  obtain ⟨p, _, hmax⟩ := hK.exists_isMaxOn hne hc.norm
  refine ⟨‖f (g p)‖, norm_nonneg _, ?_⟩
  intro z hz
  have hv : |z.im| ≤ r := hz
  let k : ℤ := ⌊z.re / period⌋
  let x : ℝ := z.re - (k : ℝ) * period
  have hk : (k : ℝ) ≤ z.re / period := Int.floor_le _
  have hk' : z.re / period < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x ∈ Icc (0 : ℝ) period := by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp hk)
    · dsimp only [x]
      linarith [(div_lt_iff₀ hp).mp hk']
  have he : row f z.im z.re = row f z.im x := by
    simpa only [zsmul_eq_mul, x, sub_add_cancel] using
      (inversion_row_periodic hf z.im).zsmul k x
  have hzrow : row f z.im z.re = f z := by
    rw [row, Complex.re_add_im]
  rw [← hzrow, he]
  exact hmax (show (x, z.im) ∈ K from ⟨hx, abs_le.mp hv⟩)

private lemma inversion_row_summable {s r M : ℝ}
    (hs : 0 < s) (hr : s < r) (hm : 0 ≤ M)
    {f : Fn} (hf : StripFunction r f)
    (hb : ∀ z ∈ strip r, ‖f z‖ ≤ M)
    (v : ℝ) (hv : |v| ≤ s) :
    Summable (fun n : ℤ => ‖coefficient (row f v) n‖) := by
  have hr₀ : 0 < r := hs.trans hr
  have hshift := coefficient_shift hr₀ hf
  have hdecay : ∀ n : ℤ, ‖coefficient (row f v) n‖ ≤
      M * Real.exp (-(r-s) * |(n : ℝ)|) := by
    intro n
    refine (coefficient_decay hr₀ hf hshift hb v (hv.trans hr.le) n).trans ?_
    apply mul_le_mul_of_nonneg_left _ hm
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (sub_le_sub_left hv r)) (abs_nonneg _)
  have hsum : Summable (coefficient (row f v)) :=
    (geometric_tail hs hr hm (coefficient (row f v)) hdecay).1
  exact hsum.norm

private lemma inversion_wave_row (t : ℝ) (z : ℂ) :
    wave t z = (Real.exp (-t * z.im) : ℂ) * wave t z.re := by
  unfold wave
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_neg]
  congr 1
  calc
    Complex.I * (t : ℂ) * z =
        Complex.I * (t : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
    _ = Complex.I * (t : ℂ) * (z.re : ℂ) +
        (t : ℂ) * (z.im : ℂ) * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem invert_rows {r d : ℝ} (hd : 0 < d) (hr : d < r) {f : Fn}
    (hf : StripFunction r f) :
    ∀ z ∈ strip (r-d), (∑' n : ℤ, coefficient (row f 0) n * wave n z) = f z := by
  have hr₀ : 0 < r := hd.trans hr
  have hs : 0 < r - d := sub_pos.mpr hr
  have hsr : r - d < r := sub_lt_self r hd
  obtain ⟨M, hm, hb⟩ := inversion_strip_bound hr₀ hf
  have hshift := coefficient_shift hr₀ hf
  intro z hz
  have hv : |z.im| ≤ r - d := hz
  have hvr : |z.im| ≤ r := hv.trans hsr.le
  have hc := inversion_row_continuous hf z.im hvr
  have hp := inversion_row_periodic hf z.im
  have hsum := inversion_row_summable hs hsr hm hf hb z.im hv
  calc
    (∑' n : ℤ, coefficient (row f 0) n * wave n z) =
        ∑' n : ℤ, coefficient (row f z.im) n * wave n z.re := by
          apply tsum_congr
          intro n
          rw [hshift z.im hvr n, inversion_wave_row (n : ℝ) z, mul_assoc]
    _ = row f z.im z.re := wave_inversion (row f z.im) hc hp hsum z.re
    _ = f z := by rw [row, Complex.re_add_im]

end TwistBand
