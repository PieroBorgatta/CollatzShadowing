/-
Source: PROOF_EN.md §3, the head, middle and tail estimates at sigma = 1.
The estimates in this file concern the real scalar majorants.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Green
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring

namespace CollatzShadowing.LogFloor

noncomputable def criticalSplit (L : ℝ) : ℕ :=
  ⌊L + Real.log (L + 2) / Real.log (3 / 2)⌋₊ + 1

theorem critical_head_bound_real {L θ : ℝ} (hL : 1 ≤ L) (hθ₀ : 1 / 16 < θ) (hθ₁ : θ < 1) :
    (∑ k ∈ Finset.range (⌊L⌋₊ + 1), L ^ (-θ) * (L - (k : ℝ) + 1) ^ (θ - 1)) < 18 := by
  let n := ⌊L⌋₊
  have hn : (n : ℝ) ≤ L := Nat.floor_le (zero_le_one.trans hL)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hθ : 0 < θ := lt_trans (by norm_num) hθ₀
  have hpow : L ^ (-θ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show -θ ≤ 0 by linarith)
  have hsum : (∑ k ∈ Finset.range (n + 1), (L - (k : ℝ) + 1) ^ (θ - 1)) ≤
      ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (θ - 1) := by
    rw [← Finset.sum_range_reflect (fun j => ((j : ℝ) + 1) ^ (θ - 1))]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hkn]
    exact Real.rpow_le_rpow_of_nonpos (by
      have hh : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith) (by linarith) (by linarith)
  have hp₁ := critical_head_power_sum n hθ hθ₁.le
  have hnp : ((n : ℝ) + 1) ^ θ ≤ (L + 1) ^ θ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hθ.le
  have hsum' : (∑ k ∈ Finset.range (n + 1), (L - (k : ℝ) + 1) ^ (θ - 1)) ≤
      1 + (L + 1) ^ θ / θ := by
    refine hsum.trans (hp₁.trans ?_)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hθ.le)
  have hBern : (2 : ℝ) ^ θ ≤ 1 + θ := by
    simpa [one_add_one_eq_two] using (rpow_one_add_le_one_add_mul_self
      (s := (1 : ℝ)) (by norm_num) hθ.le hθ₁.le)
  have hscaled : L ^ (-θ) * (L + 1) ^ θ ≤ 1 + θ := by
    rw [Real.rpow_neg hL₀.le, ← div_eq_inv_mul, ← Real.div_rpow (by positivity) hL₀.le]
    refine (Real.rpow_le_rpow (by positivity) ?_ hθ.le).trans hBern
    exact (div_le_iff₀ hL₀).mpr (by linarith)
  change (∑ k ∈ Finset.range (n + 1), L ^ (-θ) * (L - (k : ℝ) + 1) ^ (θ - 1)) < _
  rw [← Finset.mul_sum]
  calc
    _ ≤ L ^ (-θ) * (1 + (L + 1) ^ θ / θ) := mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = L ^ (-θ) + (L ^ (-θ) * (L + 1) ^ θ) / θ := by rw [mul_add, mul_one, mul_div_assoc]
    _ ≤ 1 + (1 + θ) / θ := add_le_add hpow (div_le_div_of_nonneg_right hscaled hθ.le)
    _ < 18 := by
      have h := (div_lt_iff₀ hθ).mpr (show 1 + θ < 17 * θ by linarith)
      linarith

theorem critical_middle_bound_real {L θ : ℝ} (hL : 1 ≤ L) (hθ : 1 / 16 < θ) :
    ((criticalSplit L - (⌊L⌋₊ + 1) : ℕ) : ℝ) * L ^ (-θ) < 37 / 2 := by
  let ell := Real.log (3 / 2)
  let W := Real.log (L + 2) / ell
  have hell : 2 / 5 < ell := critical_log_constants.1
  have hell₀ : 0 < ell := lt_trans (by norm_num) hell
  have hW : 0 ≤ W := div_nonneg (Real.log_nonneg (by linarith)) hell₀.le
  have hfloor :
      (⌊L + W⌋₊ : ℝ) ≤ L + W := Nat.floor_le (by linarith)
  have hn : L < (⌊L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcount :
      ((criticalSplit L - (⌊L⌋₊ + 1) : ℕ) : ℝ) ≤ W + 1 := by
    by_cases h : ⌊L⌋₊ + 1 ≤ criticalSplit L
    · rw [Nat.cast_sub h]
      simp only [criticalSplit, Nat.cast_add, Nat.cast_one]
      change (⌊L + W⌋₊ : ℝ) + 1 - ((⌊L⌋₊ : ℝ) + 1) ≤ W + 1
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      linarith
  have hW' : W ≤ 5 / 2 * Real.log (L + 2) := by
    apply (div_le_iff₀ hell₀).mpr
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (5 / 2) * ell by linarith)
      (Real.log_nonneg (show (1 : ℝ) ≤ L + 2 by linarith))
    nlinarith only [hh]
  have hpow : L ^ (-θ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show -θ ≤ 0 by linarith)
  have hmiddle := critical_middle_log hL hθ
  calc
    _ ≤ (5 / 2 * Real.log (L + 2) + 1) * L ^ (-θ) :=
      mul_le_mul_of_nonneg_right (hcount.trans (by linarith)) (by positivity)
    _ = 5 / 2 * (L ^ (-θ) * Real.log (L + 2)) + L ^ (-θ) := by ring
    _ < 37 / 2 := by linarith

theorem critical_tail_bound_real (y : ℝ) (hy : 0 ≤ y)
    (hL : 1 ≤ Real.log (y + 1) / Real.log (3 / 2)) :
    let L := Real.log (y + 1) / Real.log (3 / 2)
    let N := criticalSplit L
    (2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3) < 63 := by
  dsimp only
  let ell := Real.log (3 / 2)
  let L := Real.log (y + 1) / ell
  let N := criticalSplit L
  change (2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3) < _
  have hell : 2 / 5 < ell := critical_log_constants.1
  have hell₀ : 0 < ell := lt_trans (by norm_num) hell
  have hLy : L * ell = Real.log (y + 1) := div_mul_cancel₀ _ hell₀.ne'
  have hL2 : 0 < L + 2 := by linarith
  have hN₁ : L + Real.log (L + 2) / ell < (N : ℝ) := by
    simpa [N, criticalSplit, ell] using Nat.lt_floor_add_one (L + Real.log (L + 2) / ell)
  have hN₂ : (N : ℝ) ≤ 7 / 2 * (L + 1) := by
    have hlog := Real.log_le_sub_one_of_pos hL2
    have hW : 0 ≤ Real.log (L + 2) / ell :=
      div_nonneg (Real.log_nonneg (by linarith)) hell₀.le
    have hn := Nat.floor_le (show 0 ≤ L + Real.log (L + 2) / ell by linarith)
    have hW' : Real.log (L + 2) / ell ≤ 5 / 2 * (L + 1) := by
      apply (div_le_iff₀ hell₀).mpr
      have hu := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (5 / 2) * ell by linarith)
        (show 0 ≤ L + 1 by linarith)
      nlinarith only [hlog, hu]
    simp only [N, criticalSplit, Nat.cast_add, Nat.cast_one]
    change (⌊L + Real.log (L + 2) / ell⌋₊ : ℝ) + 1 ≤ _
    linarith
  have hg : (2 / 3 : ℝ) ^ N ≤ ((y + 1) * (L + 2))⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    have hstrict : Real.log (y + 1) + Real.log (L + 2) < (N : ℝ) * ell := by
      have h := mul_lt_mul_of_pos_right hN₁ hell₀
      rw [add_mul, hLy, div_mul_cancel₀ _ hell₀.ne'] at h
      exact h
    calc
      _ ≤ Real.exp (-(Real.log (y + 1) + Real.log (L + 2))) :=
        Real.exp_le_exp.mpr (by nlinarith only [hstrict])
      _ = _ := by
        rw [← Real.log_mul (by positivity) hL2.ne', Real.exp_neg, Real.exp_log (by positivity)]
  have hN₀ : (0 : ℝ) ≤ N := by positivity
  calc
    _ ≤ ((y + 1) * (L + 2))⁻¹ * (y * (18 * (N : ℝ) + 42) + 3) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ (18 * (N : ℝ) + 45) / (L + 2) := by
      rw [← div_eq_inv_mul]
      apply (div_le_div_iff₀ (by positivity) hL2).mpr
      have hv : y * (18 * (N : ℝ) + 42) + 3 ≤ (18 * (N : ℝ) + 45) * (y + 1) := by
        nlinarith only [hy, hN₀]
      nlinarith only [mul_le_mul_of_nonneg_right hv hL2.le]
    _ < 63 := by
      apply (div_lt_iff₀ hL2).mpr
      linarith

/-- The early part for the full power range in PROOF_EN.md §3. -/
theorem power_head_bound_real {L θ σ : ℝ} (hL : 1 ≤ L) (hθ₀ : 1 / 16 < θ)
    (hθ₁ : θ < 1) (hσ₀ : 1 ≤ σ) (hσ₁ : σ ≤ 17 / 16) :
    let δ := θ + 1 - σ
    (∑ k ∈ Finset.range (⌊L⌋₊ + 1), L ^ (-θ) * (L - (k : ℝ) + 1) ^ (θ - σ)) ≤
      (1 + (2 : ℝ) ^ δ / δ) * L ^ (1 - σ) := by
  dsimp only
  let δ := θ + 1 - σ
  let n := ⌊L⌋₊
  have hn : (n : ℝ) ≤ L := Nat.floor_le (zero_le_one.trans hL)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hδ₀ : 0 < δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hd : θ - σ = δ - 1 := by dsimp [δ]; ring
  have hsum : (∑ k ∈ Finset.range (n + 1), (L - (k : ℝ) + 1) ^ (δ - 1)) ≤
      ∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (δ - 1) := by
    rw [← Finset.sum_range_reflect (fun j => ((j : ℝ) + 1) ^ (δ - 1)) (n + 1)]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hkn]
    exact Real.rpow_le_rpow_of_nonpos (by
      have hh : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith) (by linarith) (by linarith)
  have hp := critical_head_power_sum n hδ₀ hδ₁
  have hpow : ((n : ℝ) + 1) ^ δ ≤ (2 * L) ^ δ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hδ₀.le
  have hS : (∑ k ∈ Finset.range (n + 1), (L - (k : ℝ) + 1) ^ (δ - 1)) ≤
      1 + (2 * L) ^ δ / δ := by
    exact hsum.trans (hp.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (by linarith) hδ₀.le)))
  have hcombined : L ^ (-θ) * L ^ δ = L ^ (1 - σ) := by
    rw [← Real.rpow_add hL₀, show -θ + δ = 1 - σ by dsimp [δ]; ring]
  have hbase : L ^ (-θ) ≤ L ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by dsimp [δ] at hδ₀; linarith)
  change (∑ k ∈ Finset.range (n + 1), L ^ (-θ) * (L - (k : ℝ) + 1) ^ (θ - σ)) ≤
    (1 + (2 : ℝ) ^ δ / δ) * L ^ (1 - σ)
  rw [hd, ← Finset.mul_sum]
  calc
    _ ≤ L ^ (-θ) * (1 + (2 * L) ^ δ / δ) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = L ^ (-θ) + 2 ^ δ / δ * (L ^ (-θ) * L ^ δ) := by
      rw [Real.mul_rpow (by norm_num) hL₀.le]
      ring
    _ ≤ (1 + (2 : ℝ) ^ δ / δ) * L ^ (1 - σ) := by
      rw [hcombined, add_mul, one_mul]
      exact add_le_add hbase le_rfl

/-- The logarithmic factor in the middle part at general positive margin. -/
theorem power_middle_log_bound_real {L θ σ : ℝ} (hL : 1 ≤ L)
    (hδ : 0 < θ + 1 - σ) :
    L ^ (-θ) * Real.log (L + 2) ≤
      (Real.log 3 + (θ + 1 - σ)⁻¹) * L ^ (1 - σ) := by
  let δ := θ + 1 - σ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hδ₀ : 0 < δ := hδ
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog := Real.log_le_log (by linarith : 0 < L + 2) (by linarith : L + 2 ≤ 3 * L)
  rw [Real.log_mul (by norm_num) hL₀.ne'] at hlog
  have hd : δ * Real.log L ≤ L ^ δ := by
    have h := Real.add_one_le_exp (Real.log L * δ)
    rw [Real.rpow_def_of_pos hL₀]
    linarith only [h, mul_comm δ (Real.log L)]
  have he : Real.log L ≤ δ⁻¹ * L ^ δ := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hδ₀).mpr (by simpa [mul_comm] using hd)
  have hcombined : L ^ (-θ) * L ^ δ = L ^ (1 - σ) := by
    rw [← Real.rpow_add hL₀, show -θ + δ = 1 - σ by dsimp [δ]; ring]
  have hbase : L ^ (-θ) ≤ L ^ (1 - σ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by dsimp [δ] at hδ₀; linarith)
  calc
    _ ≤ L ^ (-θ) * (Real.log 3 + Real.log L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ L ^ (-θ) * (Real.log 3 + δ⁻¹ * L ^ δ) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
    _ = L ^ (-θ) * Real.log 3 + δ⁻¹ * (L ^ (-θ) * L ^ δ) := by ring
    _ ≤ _ := by
      rw [hcombined, add_mul]
      exact add_le_add
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hbase (Real.log_nonneg (by norm_num)))
        le_rfl

#print axioms power_head_bound_real
#print axioms power_middle_log_bound_real
#print axioms critical_head_bound_real
#print axioms critical_middle_bound_real
#print axioms critical_tail_bound_real

end CollatzShadowing.LogFloor
