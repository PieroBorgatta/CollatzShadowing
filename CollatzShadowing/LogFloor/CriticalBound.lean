/-
Source: PROOF_EN.md §3, the critical Green bound at sigma = 1.
The bound is conditional on Gap (103/200).
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GreenPaths
import CollatzShadowing.LogFloor.GreenBounds

open scoped ENNReal

namespace CollatzShadowing.LogFloor

private theorem depthApply_mono {f g : ℕ → ℝ≥0∞} (h : f ≤ g) (k : ℕ) :
    depthApply f k ≤ depthApply g k := by
  induction k with
  | zero => exact h
  | succ k ih => exact K_mono ih

theorem logFloorPower_le_one {σ : ℝ} (hσ : 0 ≤ σ) (x : ℕ) :
    logFloorPower σ x ≤ 1 := by
  unfold logFloorPower
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg x))
  have hbase : 0 < (1 + Real.log ((x : ℝ) + 1))⁻¹ := by positivity
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow hbase.le (inv_le_one_of_one_le₀ (by linarith)) hσ

theorem depthLength_one_le {y : ℕ} (hy : IsUnitOdd y) : 1 ≤ depthLength y := by
  have hell : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hell).mpr
  rw [one_mul]
  have hyn : 0 < y := by have := hy.1; omega
  apply Real.log_le_log (by norm_num)
  have hy₂ : (1 : ℝ) ≤ y := by exact_mod_cast hyn
  linarith

private theorem ofReal_sum_bound (s : Finset ℕ) (u : ℕ → ℝ≥0∞) (v : ℕ → ℝ) (b : ℝ)
    (huv : ∀ i ∈ s, u i ≤ ENNReal.ofReal (v i))
    (hv : ∀ i ∈ s, 0 ≤ v i)
    (hb : 0 < b) (hs : (∑ i ∈ s, v i) < b) :
    (∑ i ∈ s, u i) < ENNReal.ofReal b := by
  calc
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (v i) := Finset.sum_le_sum huv
    _ = ENNReal.ofReal (∑ i ∈ s, v i) := (ENNReal.ofReal_sum_of_nonneg hv).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff hb).mpr hs

theorem power_depth_bound_real {σ : ℝ} (hσ : 1 ≤ σ) {y : ℕ} (hy : IsUnitOdd y)
    (k : ℕ) (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    (discountedK^[k]) (logFloorPower σ) y ≤
      ENNReal.ofReal (((5 / 3 : ℝ) * (4 : ℝ) ^ σ) * (depthLength y ^ (-criticalTheta) *
        depthRemaining k y ^ (criticalTheta - σ))) := by
  have hp := discounted_depth_le hσ k y hy hgap
  have hL : 0 < depthLength y := zero_lt_one.trans_le (depthLength_one_le hy)
  have ht : 0 < depthRemaining k y := by unfold depthRemaining; split_ifs <;> linarith
  have heq : ((5 / 3 : ℝ) * (4 : ℝ) ^ σ) * (depthLength y ^ (-criticalTheta) *
      depthRemaining k y ^ (criticalTheta - σ)) = (5 / 3 : ℝ) * depthUpper σ k y := by
    unfold depthUpper
    rw [show criticalTheta - σ = -(σ - criticalTheta) by ring, Real.rpow_neg hL.le,
      Real.rpow_neg ht.le]
    field_simp [Real.rpow_pos_of_pos hL criticalTheta |>.ne',
      Real.rpow_pos_of_pos ht (σ - criticalTheta) |>.ne']
    <;> ring
  rw [heq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simpa using hp

private theorem critical_depth_bound_real {y : ℕ} (hy : IsUnitOdd y) (k : ℕ)
    (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    (discountedK^[k]) (logFloorPower 1) y ≤
      ENNReal.ofReal ((20 / 3 : ℝ) * (depthLength y ^ (-criticalTheta) *
        depthRemaining k y ^ (criticalTheta - 1))) := by
  have hp := power_depth_bound_real (by norm_num : (1 : ℝ) ≤ 1) hy k hgap
  norm_num [Real.rpow_one] at hp ⊢
  exact hp

theorem discounted_green_tail_le_of_le_one (f : ℕ → ℝ≥0∞) (hf : ∀ x, f x ≤ 1)
    (N y : ℕ) (hN : 0 < N) (hy : IsUnitOdd y) :
    (∑' j : ℕ, (discountedK^[N + j]) f y) ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ N * ((y : ℝ) * (18 * (N : ℝ) + 42) + 3)) := by
  let V (j : ℕ) := (2 / 3 : ℝ) ^ (N + j) * ((6 * (↑(N + j) : ℝ) + 2) * (y : ℝ) + 1)
  have hVnonneg (j : ℕ) : 0 ≤ V j := by dsimp [V]; positivity
  have hs := discounted_affine_tail_hasSum N (y : ℝ)
  have hs' : Summable V := hs.summable
  have hcast : ENNReal.ofReal (2 / 3 : ℝ) = (2 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hv (j : ℕ) : (discountedK^[N + j]) f y ≤ ENNReal.ofReal (V j) := by
    have h := (depthApply_mono hf (N + j) y).trans
      (fixed_target_tail (by omega : 1 ≤ N + j) hy)
    have hmul := mul_le_mul_right h ((2 / 3 : ℝ≥0∞) ^ (N + j))
    unfold V
    rw [discounted_iter_apply, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), hcast]
    convert hmul using 1
    norm_cast
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (V j) := ENNReal.tsum_le_tsum hv
    _ = ENNReal.ofReal (∑' j : ℕ, V j) := (ENNReal.ofReal_tsum_of_nonneg hVnonneg hs').symm
    _ = _ := congrArg ENNReal.ofReal hs.tsum_eq

/-- Boundedness at the critical floor, conditional on the explicit gap. -/
theorem critical_green_lt_307 (y : ℕ) (hy : IsUnitOdd y)
    (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    green (logFloorPower 1) y < 307 := by
  let L := depthLength y
  let N := criticalSplit L
  let n := ⌊L⌋₊ + 1
  let A (k : ℕ) := (discountedK^[k]) (logFloorPower 1) y
  have hL : 1 ≤ L := depthLength_one_le hy
  have hell : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hθ₀ := critical_theta_range.1
  have hθ₁ := critical_theta_range.2
  have hnN : n ≤ N := by
    unfold n N criticalSplit
    apply Nat.add_le_add_right
    apply Nat.floor_mono
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith)) hell.le)
  have hNpositive : 0 < N := by unfold N criticalSplit; omega
  have hhead : (∑ k ∈ Finset.range n, A k) < ENNReal.ofReal ((20 / 3 : ℝ) * 18) := by
    let V (k : ℕ) := (20 / 3 : ℝ) * (L ^ (-criticalTheta) *
      (L - (k : ℝ) + 1) ^ (criticalTheta - 1))
    have hkn (k : ℕ) (hk : k ∈ Finset.range n) : (k : ℝ) ≤ L := by
      have hh : k ≤ ⌊L⌋₊ := by have := Finset.mem_range.mp hk; dsimp [n] at this; omega
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))
    refine ofReal_sum_bound _ A V _ ?_ ?_ (by norm_num) ?_
    · intro k hk
      have h := critical_depth_bound_real hy k hgap
      simpa only [depthRemaining, if_pos (hkn k hk), V, A, L] using h
    · intro k hk
      have ht : 0 < L - (k : ℝ) + 1 := by linarith [hkn k hk]
      dsimp [V]
      positivity
    · simp only [V, ← Finset.mul_sum]
      refine mul_lt_mul_of_pos_left ?_ (by norm_num)
      rw [Finset.mul_sum]
      exact critical_head_bound_real hL hθ₀ hθ₁
  have hmiddle : (∑ k ∈ Finset.Ico n N, A k) < ENNReal.ofReal ((20 / 3 : ℝ) * (37 / 2)) := by
    let V (_ : ℕ) := (20 / 3 : ℝ) * L ^ (-criticalTheta)
    refine ofReal_sum_bound _ A V _ ?_ (fun _ _ => by dsimp [V]; positivity) (by norm_num) ?_
    · intro k hk
      have hkl : L < (k : ℝ) := by
        have hfloor := Nat.lt_floor_add_one L
        exact hfloor.trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
      have h := critical_depth_bound_real hy k hgap
      simpa only [depthRemaining, if_neg hkl.not_ge, Real.one_rpow, mul_one, V, A, L] using h
    · simp only [V, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      convert mul_lt_mul_of_pos_left (critical_middle_bound_real hL hθ₀)
        (by norm_num : (0 : ℝ) < 20 / 3) using 1 <;> ring
  have htail : (∑' j : ℕ, A (N + j)) < ENNReal.ofReal 63 := by
    refine (discounted_green_tail_le_of_le_one (logFloorPower 1)
      (logFloorPower_le_one (by norm_num)) N y hNpositive hy).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
      (critical_tail_bound_real (y : ℝ) (by positivity) hL)
  have hfull : green (logFloorPower 1) y =
      (∑ k ∈ Finset.range n, A k) + (∑ k ∈ Finset.Ico n N, A k) + ∑' j : ℕ, A (N + j) := by
    change (∑' k : ℕ, A k) = _
    rw [Finset.sum_range_add_sum_Ico _ hnN]
    have hs : Summable (fun j : ℕ => A (j + N)) := ENNReal.summable
    simpa only [Nat.add_comm N] using (hs.sum_add_tsum_nat_add' (f := A) (k := N)).symm
  rw [hfull]
  have hmidF : ENNReal.ofReal ((20 / 3 : ℝ) * (37 / 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have htailF : ENNReal.ofReal (63 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpref : (∑ k ∈ Finset.range n, A k) + (∑ k ∈ Finset.Ico n N, A k) <
      ENNReal.ofReal ((20 / 3 : ℝ) * 18) + ENNReal.ofReal ((20 / 3 : ℝ) * (37 / 2)) :=
    (add_le_add le_rfl hmiddle.le).trans_lt (ENNReal.add_lt_add_right hmidF hhead)
  have hh : (∑ k ∈ Finset.range n, A k) + (∑ k ∈ Finset.Ico n N, A k) + ∑' j : ℕ, A (N + j) <
      ENNReal.ofReal ((20 / 3 : ℝ) * 18) + ENNReal.ofReal ((20 / 3 : ℝ) * (37 / 2)) +
        ENNReal.ofReal 63 :=
    (add_le_add le_rfl htail.le).trans_lt (ENNReal.add_lt_add_right htailF hpref)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh
  have hr : ENNReal.ofReal ((20 / 3 : ℝ) * 18 + (20 / 3) * (37 / 2) + 63) <
      ENNReal.ofReal 307 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    linarith only [critical_Green_cap_arithmetic]
  simpa using hh.trans hr

#print axioms discounted_green_tail_le_of_le_one
#print axioms power_depth_bound_real
#print axioms critical_green_lt_307

end CollatzShadowing.LogFloor
