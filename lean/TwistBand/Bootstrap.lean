-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import TwistBand.Motion
public import TwistBand.Secant

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace TwistBand
open Motion

private theorem bootstrap_count (t s C m : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hsq : s^2 = t) (hs1 : s ≤ 1)
    (hC : 0 < C) (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧
      (N : ℝ) * C * t^2 + (2*C*t + (N : ℝ)*C*t^2) / ((N : ℝ)*m) ≤
        (2*C + 4*C/m) * (t*s) := by
  let N : ℕ := ⌈1 / s⌉₊
  have hlo : 1 / s ≤ (N : ℝ) := Nat.le_ceil _
  have hup : (N : ℝ) < 1 / s + 1 :=
    Nat.ceil_lt_add_one (show 0 ≤ 1 / s by positivity)
  have hnR : 0 < (N : ℝ) :=
    lt_of_lt_of_le (show 0 < 1 / s by positivity) hlo
  have hn : 0 < N := by exact_mod_cast hnR
  have hNslo : 1 ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp hlo
  have hNsup : (N : ℝ) * s ≤ 2 := by
    calc
      (N : ℝ) * s ≤ (1 / s + 1) * s :=
        mul_le_mul_of_nonneg_right hup.le hs.le
      _ = 1 + s := by rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
      _ ≤ 2 := by linarith
  have hfirst : (N : ℝ) * C * t^2 ≤ 2*C*(t*s) := by
    calc
      (N : ℝ) * C * t^2 = ((N : ℝ) * s) * (C * (t*s)) := by
        rw [← hsq]
        ring
      _ ≤ 2 * (C * (t*s)) :=
        mul_le_mul_of_nonneg_right hNsup (by positivity)
      _ = 2*C*(t*s) := by ring
  have hsecond :
      (2*C*t + (N : ℝ)*C*t^2) / ((N : ℝ)*m) ≤ (4*C/m)*(t*s) := by
    apply (div_le_iff₀ (mul_pos hnR hm)).2
    calc
      2*C*t + (N : ℝ)*C*t^2 ≤ 2*C*t + 2*C*(t*s) :=
        add_le_add le_rfl hfirst
      _ ≤ 2*C*t + 2*C*(t*1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs1 ht.le) (by positivity))
      _ = (4*C*t)*1 := by ring
      _ ≤ (4*C*t)*((N : ℝ)*s) :=
        mul_le_mul_of_nonneg_left hNslo (by positivity)
      _ = (4*C/m)*(t*s)*((N : ℝ)*m) := by
        field_simp <;> ring
  refine ⟨N, hn, ?_⟩
  rw [add_mul (2*C) (4*C/m)]
  exact add_le_add hfirst hsecond

private theorem bootstrap_orbit (U W b : ℝ → ℝ) (α y t s C m : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hsq : s^2 = t) (hs1 : s ≤ 1)
    (hC : 0 < C) (hm : 0 < m)
    (hu : ∀ x, |U x| ≤ C*t)
    (hb : ∀ x, m ≤ b x)
    (hv : ∀ x, |W (x+α) - W x| ≤ C*t^2)
    (he : ∀ x, |U (x+α) - U x - b x * W x| ≤ C*t^2) :
    |W y| ≤ (2*C + 4*C/m) * (t*s) := by
  obtain ⟨N, hn, hbound⟩ := bootstrap_count t s C m ht hs hsq hs1 hC hm
  let z : ℕ → ℝ := fun j => y + (j : ℝ) * α
  have hz0 : z 0 = y := by simp [z]
  have hz : ∀ j : ℕ, z (j+1) = z j + α := by
    intro j
    simp [z, add_mul, add_assoc]
  have hsum := secant_sum
    (fun j => U (z j)) (fun j => W (z j)) (fun j => b (z j))
    t C m N ht.le hC.le hm hn
    (fun j _ => hu (z j))
    (fun j _ => hb (z j))
    (fun j _ => by simpa only [hz j] using hv (z j))
    (fun j _ => by simpa only [hz j] using he (z j))
  simpa only [hz0] using hsum.trans hbound

private theorem bootstrap_relative (a d w B t s M K D m : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hsq : s^2 = t) (hs1 : s ≤ 1)
    (hM : 0 < M) (hK : 0 < K) (hD : 0 < D) (hm : 0 < m)
    (ha : m*t ≤ |a|) (hB : |B| ≤ M)
    (hw : |w| ≤ D*(t*s)) (he : |d - B*w| ≤ K*t^2) :
    |d/a| ≤ (M*D + K)/m * s := by
  have ha0 : 0 < |a| := lt_of_lt_of_le (mul_pos hm ht) ha
  have hts : t ≤ s := by
    calc
      t = s*s := by rw [← pow_two, hsq]
      _ ≤ s*1 := mul_le_mul_of_nonneg_left hs1 hs.le
      _ = s := mul_one _
  rw [abs_div, div_le_iff₀ ha0]
  calc
    |d| = |(d - B*w) + B*w| := by rw [sub_add_cancel]
    _ ≤ |d - B*w| + |B*w| := abs_add_le _ _
    _ ≤ K*t^2 + M*(D*(t*s)) := by
      rw [abs_mul]
      exact add_le_add he (mul_le_mul hB hw (abs_nonneg _) hM.le)
    _ ≤ K*(t*s) + M*(D*(t*s)) := by
      rw [pow_two]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hts ht.le) hK.le) le_rfl
    _ = (M*D + K)/m * s * (m*t) := by
      field_simp <;> ring
    _ ≤ (M*D + K)/m * s * |a| :=
      mul_le_mul_of_nonneg_left ha (by positivity)

theorem gain_of_first_order {γ V b : ℝ → ℝ} {α : ℝ}
    (hb : boundedSecants γ V b)
    (hf : firstOrder (u V) (v γ V) b α) : gain (u V) α := by
  obtain ⟨m, M, hm, hM, hbnds, hsec⟩ := hb
  obtain ⟨K, r, hK, hr, hstep⟩ := hf
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let C := M + K
  have hC : 0 < C := add_pos hMpos hK
  have hMC : M ≤ C := le_add_of_nonneg_right hK.le
  have hKC : K ≤ C := le_add_of_nonneg_left hMpos.le
  let D := 2*C + 4*C/m
  have hD : 0 < D := by
    unfold D
    positivity
  let L := (M*D + K)/m
  have hL : 0 < L := by
    unfold L
    positivity
  refine ⟨L, min r (min 1 ((1 / 2 / L)^2)), hL,
    lt_min hr (lt_min zero_lt_one (by positivity)), ?_⟩
  intro h hh hsmall y
  obtain ⟨hhr, hrest⟩ := le_min_iff.mp hsmall
  obtain ⟨h1, h2⟩ := le_min_iff.mp hrest
  let s := Real.sqrt |h|
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have hsq : s^2 = |h| := Real.sq_sqrt hh.le
  have hs1 : s ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hsL : L*s ≤ 1/2 := by
    rw [mul_comm L s, ← le_div_iff₀ hL]
    calc
      s ≤ Real.sqrt ((1 / 2 / L)^2) := Real.sqrt_le_sqrt h2
      _ = 1 / 2 / L := Real.sqrt_sq (by positivity)
  have herr : K*h^2 ≤ C * |h|^2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right hKC (sq_nonneg _)
  have hv : |v γ V h y| ≤ D * (|h| * s) :=
    bootstrap_orbit (u V h) (v γ V h) b α y (|h|) s C m
      hh hs hsq hs1 hC hm
      (fun x => (hsec h x).2.1.trans
        (mul_le_mul_of_nonneg_right hMC hh.le))
      (fun x => (hbnds x).1)
      (fun x => (hstep h hh hhr x).1.trans herr)
      (fun x => (hstep h hh hhr x).2.trans herr)
  have hby : |b y| ≤ M := by
    rw [abs_of_pos (lt_of_lt_of_le hm (hbnds y).1)]
    exact (hbnds y).2.1
  have he : |u V h (y+α) - u V h y - b y * v γ V h y| ≤ K * |h|^2 := by
    rw [sq_abs]
    exact (hstep h hh hhr y).2
  have hgain : |(u V h (y+α) - u V h y) / u V h y| ≤ L*s :=
    bootstrap_relative (u V h y) (u V h (y+α) - u V h y)
      (v γ V h y) (b y) (|h|) s M K D m
      hh hs hsq hs1 hMpos hK hD hm (hsec h y).1 hby hv he
  exact ⟨hgain.trans hsL, hgain⟩

end TwistBand
