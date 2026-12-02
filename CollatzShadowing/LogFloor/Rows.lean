/-
Source: PROOF_EN.md §1, formulas (1)–(2) and the all-word comparison.
The residue row identities and geometric upper bound hold for every ENNReal tilt.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

open scoped ENNReal

namespace CollatzShadowing.LogFloor

def invEdge (e : ℕ) (y : ℤ) : ℤ := (2 ^ e * y - 1) / 3

noncomputable def row (z : ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0, _ => 1
  | k + 1, y => ∑' e : ℕ,
      if (2 ^ (e + 1) * y) % 3 = 1 then z ^ e * row z k (invEdge (e + 1) y) else 0

private theorem invEdge_modEq {k e : ℕ} {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ (k + 1)]) :
    invEdge e y ≡ invEdge e y' [ZMOD (3 : ℤ) ^ k] := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp h
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨2 ^ e * q, ?_⟩
  have hn : (2 : ℤ) ^ e * y' - 1 =
      (2 : ℤ) ^ e * y - 1 + 3 * ((3 : ℤ) ^ k * (2 ^ e * q)) := by
    rw [hq, pow_succ]
    ring
  unfold invEdge
  rw [hn, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]

theorem row_periodic (z : ℝ≥0∞) (k : ℕ) {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ k]) : row z k y = row z k y' := by
  induction k generalizing y y' with
  | zero => rfl
  | succ k ih =>
      have h₃ : y ≡ y' [ZMOD 3] :=
        h.of_dvd ⟨3 ^ k, by rw [pow_succ, mul_comm]⟩
      simp only [row]
      apply tsum_congr
      intro e
      rw [(h₃.mul_left (2 ^ (e + 1))).eq, ih (invEdge_modEq h)]

theorem row_zero_of_three_dvd (z : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k)
    {y : ℤ} (hy : 3 ∣ y) : row z k y = 0 := by
  cases k with
  | zero => omega
  | succ k =>
      rw [row, ENNReal.tsum_eq_zero]
      intro e
      have hh := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hy ((2 : ℤ) ^ (e + 1)))
      simp [hh]

theorem row_step (z : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) (y : ℤ) :
    row z k y = z * row z k (2 * y) +
      (if y % 3 = 2 then row z (k - 1) (invEdge 1 y) else 0) := by
  cases k with
  | zero => omega
  | succ k =>
      have ht (e : ℕ) :
          (if (2 ^ (e + 1 + 1) * y) % 3 = 1 then
            z ^ (e + 1) * row z k (invEdge (e + 1 + 1) y) else 0) =
          z * (if (2 ^ (e + 1) * (2 * y)) % 3 = 1 then
            z ^ e * row z k (invEdge (e + 1) (2 * y)) else 0) := by
        have hpow : (2 : ℤ) ^ (e + 1 + 1) * y = 2 ^ (e + 1) * (2 * y) := by
          rw [pow_succ, mul_assoc]
        have hedge : invEdge (e + 1 + 1) y = invEdge (e + 1) (2 * y) := by
          unfold invEdge
          rw [hpow]
        rw [hpow, hedge]
        split_ifs
        · rw [pow_succ, mul_comm (z ^ e) z, mul_assoc]
        · simp
      have hy : (2 * y) % 3 = 1 ↔ y % 3 = 2 := by omega
      conv_lhs => rw [row, tsum_eq_zero_add' ENNReal.summable]
      conv in row z (k + 1) (2 * y) => rw [row]
      rw [← ENNReal.tsum_mul_left, add_comm]
      congr 1
      · exact tsum_congr ht
      · simpa only [zero_add, pow_one, pow_zero, one_mul, Nat.add_sub_cancel] using
          (if_congr hy rfl rfl :
            (if (2 * y) % 3 = 1 then row z k (invEdge 1 y) else 0) =
              (if y % 3 = 2 then row z k (invEdge 1 y) else 0))

theorem row_class_one (z : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) {y : ℤ}
    (hy : y % 3 = 1) : row z k y = z * row z k (2 * y) := by
  have h : y % 3 ≠ 2 := by omega
  simp [row_step z hk y, h]

theorem row_class_two (z : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) {y : ℤ}
    (hy : y % 3 = 2) :
    row z k y = row z (k - 1) (invEdge 1 y) + z ^ 2 * row z k (4 * y) := by
  rw [row_step z hk y, if_pos hy, row_class_one z hk (y := 2 * y) (by omega)]
  rw [show 2 * (2 * y) = 4 * y by ring, ← mul_assoc, ← pow_two, add_comm]

theorem invEdge_one_neg_one : invEdge 1 (-1) = -1 := by decide

theorem row_neg_one (z : ℝ≥0∞) (k : ℕ) :
    row z (k + 1) (-1) = row z k (-1) + z ^ 2 * row z (k + 1) (-4) := by
  rw [row_class_two z (by omega : 1 ≤ k + 1) (by decide : (-1 : ℤ) % 3 = 2)]
  simp [invEdge_one_neg_one]

private theorem two_pow_even_modEq (n : ℕ) : (2 : ℤ) ^ (2 * n) ≡ 1 [ZMOD 3] := by
  have h : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
  simpa [pow_mul] using h.pow n

private theorem row_one_class_two (z : ℝ≥0∞) {y : ℤ} (hy : y % 3 = 2) :
    row z 1 y = ∑' n : ℕ, z ^ (2 * n) := by
  rw [row, ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  have he (n : ℕ) : (2 ^ (2 * n + 1) * y : ℤ) % 3 = 1 := by
    rw [pow_succ, mul_assoc, ((two_pow_even_modEq n).mul_right (2 * y)).eq, one_mul]
    omega
  have ho (n : ℕ) : (2 ^ (2 * n + 1 + 1) * y : ℤ) % 3 ≠ 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
      ((two_pow_even_modEq (n + 1)).mul_right y).eq, one_mul, hy]
    decide
  simp [he, ho, row]

theorem row_one (z : ℝ≥0∞) (y : ℤ) :
    row z 1 y = if y % 3 = 2 then ∑' n : ℕ, z ^ (2 * n)
      else if y % 3 = 1 then z * ∑' n : ℕ, z ^ (2 * n) else 0 := by
  split_ifs with h₂ h₁
  · exact row_one_class_two z h₂
  · rw [row_class_one z (by decide : 1 ≤ 1) h₁, row_one_class_two z (y := 2 * y) (by omega)]
  · exact row_zero_of_three_dvd z (by decide) (Int.dvd_of_emod_eq_zero (by omega))

theorem row_le_geom (z : ℝ≥0∞) (k : ℕ) (y : ℤ) :
    row z k y ≤ (∑' n : ℕ, z ^ n) ^ k := by
  induction k generalizing y with
  | zero => simp [row]
  | succ k ih =>
      rw [row, pow_succ, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro e
      split_ifs
      · rw [mul_comm (z ^ e)]
        exact mul_le_mul' (ih _) le_rfl
      · exact zero_le _

#print axioms row_periodic
#print axioms row_zero_of_three_dvd
#print axioms row_step
#print axioms row_class_one
#print axioms row_class_two
#print axioms invEdge_one_neg_one
#print axioms row_neg_one
#print axioms row_one
#print axioms row_le_geom

end CollatzShadowing.LogFloor
