-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.InnerRun
public import TwistBand.InnerBudget
public import TwistBand.JointSeries
public import TwistBand.JointEdges
public import TwistBand.JointPass
public import TwistBand.JointPassClose
public import TwistBand.JointRestrictReal
public import TwistBand.Finish

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand

namespace Joint

variable {F : Plane → Plane} {U : Set Plane} {L : ComplexPlane → ℂ}
  {Ω : Set ComplexPlane} {γ : ℝ → ℝ → ℝ} {D K : Set ℝ} {u : ℝ → ℝ} {α M ρ δ : ℝ}

private theorem trace_family {r d : ℝ} {W : Trial} (hr : 0 < r) (hd : 0 < d)
    (hK : K ⊆ D) (hW : Shape α r d W)
    (hp : ∀ t : ℝ, |t-α| < d → ∀ y : ℝ, (W y t,W (y+t:ℝ) t) ∈ Ω ∧
      inBand γ K (W y t).re (L₁ L (W y t) (W (y+t:ℝ) t)).re ∧ 0 < (slope W y t).re)
    (he : ∀ t : ℝ, |t-α| < d → ∀ y : ℝ, euler L (sectionAt W t) t y = 0) :
    StationaryFamily L Ω γ D α := by
  let T := Ioo (α-d) (α+d)
  let V := fun p : Plane => (W p.1 p.2).re
  have ha : α ∈ T := ⟨by linarith,by linarith⟩
  have ht {t : ℝ} (ht : t ∈ T) : |t-α| < d :=
    abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨han,hreal⟩ := real_trace hr hd hW
  have haxis {t : ℝ} (h : t ∈ T) (y : ℝ) : (V (y,t):ℂ) = W y t := ((hreal t h).2 y).1
  refine ⟨T,V,⟨isOpen_Ioo, inferInstance, α,ha⟩,ha,han,fun t h => (hreal t h).1,?_,?_,?_,?_⟩
  · intro t h y
    exact (((hreal t h).2 y).2).symm ▸ (hp t (ht h) y).2.2
  · intro t h y
    rw [haxis h,haxis h]
    exact (hp t (ht h) y).1
  · intro t h y
    have heq := he t (ht h) y
    have hne : deriv (sectionAt W t) y ≠ 0 := by
      have hp' := (hp t (ht h) y).2.2
      unfold slope at hp'
      intro hz
      rw [hz,Complex.zero_re] at hp'
      exact lt_irrefl _ hp'
    unfold euler at heq
    change L₁ L (V (y,t)) (V (y+t,t)) + L₂ L (V (y-t,t)) (V (y,t)) = 0
    rw [haxis h,haxis h,haxis h,Complex.ofReal_add,Complex.ofReal_sub]
    exact (mul_eq_zero.mp heq).resolve_left hne
  · intro t h y
    rw [haxis h,haxis h]
    obtain ⟨c,hc,hp'⟩ := (hp t (ht h) y).2.1
    exact ⟨c,hK hc,hp'⟩

/-- Convergence on a surviving bidisk, followed by evaluation of the Euler
equation on the real slice. Only a single correction rule is used here. -/
theorem interior_limit (gen : Generating F U Ω L)
    (ref : Reference L Ω γ K u α M ρ) (hK : K ⊆ D)
    (hd0 : 0 < δ) (hd : δ ≤ ρ/2)
    (hshift : ∀ x y : ℝ, |x-y| ≤ δ → |u x-u y| ≤ ρ/2 ∧ |deriv u x-deriv u y| ≤ ρ/2)
    (seed : Seeds L u α (δ/2)) (step : InteriorStep L u α δ) :
    StationaryFamily L Ω γ D α := by
  obtain ⟨B,hB,hstep⟩ := step
  obtain ⟨ε,hε,hen⟩ := Metric.mem_nhdsWithin_iff.mp hstep
  let a := min ε (min (δ/4) (1/2))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/a)
  obtain ⟨i,hi,hstart⟩ := seed (B*(0+4)^2) N
  let Q := (Real.convergent (α/period) i).den
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q from (Nat.zero_le _).trans_lt hi)
  let s := 1/(Q:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have hsmall : s < a := by
    unfold s
    rw [div_lt_iff₀ hq, mul_comm]
    exact (div_lt_iff₀ ha).mp (hN.trans (by exact_mod_cast hi))
  obtain ⟨hsε,hsmall'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hsm,hs1⟩ := lt_min_iff.mp hsmall'
  have hnext := hen (show s ∈ Metric.ball (0:ℝ) ε ∩ Ioi 0 from
    ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hs] using hsε,hs⟩)
  have budget := interior_budget hB hs hs1.le
  have hseq : ∃ V : ℕ → Trial, ∀ j : ℕ,
      Shape α (s/128) (s^2/128) (V j) ∧ close u α (s/128) (s^2/128) δ (V j) ∧
      small L α (s/128) (s^2/128) (goal s B j) (V j) ∧
      change α (s/128) (s^2/128) (s*(1/2:ℝ)^j) (V j) (V (j+1)) := by
    refine interior_run (B:=B) hs (by linarith) hstart ?_
    intro j V hv hn he
    obtain ⟨W,hw,hc,he'⟩ := hnext j V hv hn he
    refine ⟨W,hw,?_,fun z hz hm => (he' z hz hm).trans (budget j).2.1⟩
    exact fun z hz => ⟨(hc z hz).1.trans (budget j).1,(hc z hz).2.trans (budget j).1⟩
  obtain ⟨V,hv⟩ := hseq
  have hr : 0 < s/128 := by positivity
  have hd' : 0 < s^2/128 := by positivity
  obtain ⟨W,hw,hlim⟩ := joint_uniform hr hd' hs.le V
    (fun j => (hv j).1) (fun j => (hv j).2.2.2)
  have hrest j := shrink (half_le_self hr.le) (half_le_self hd'.le) le_rfl le_rfl
    (hv j).1 (hv j).2.1 (hv j).2.2.1
  have hn := limit_close (fun j => (hrest j).2.1) hlim
  have hδ : s^2/128/2 ≤ δ := by nlinarith
  have hp := real_pairs ref hd hshift (half_pos hr) hδ hn
  have he : Tendsto (goal s B) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun j : ℕ => s*(1/2:ℝ)^j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul s
    exact squeeze_zero (fun j => by unfold goal; positivity) (fun j => (budget j).2.2) hdecay
  have heq := limit_residual gen (half_pos hr) he (fun j => (hrest j).2.2)
    hlim (fun t ht y => (hp t ht y).1)
  exact trace_family (half_pos hr) (half_pos hd') hK hw hp heq

end Joint

end TwistBand
