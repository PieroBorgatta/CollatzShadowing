/-
Source: PROOF_EN.md §1, the potential used for the initial reflected envelope in (3).
The fourth-power inequality is the finite integer input.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GapReflectedData
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped ENNReal

namespace CollatzShadowing.LogFloor

def criticalPotentialCoeff (n : ℤ) : ℕ :=
  reflectedCoefficients.getD ((n % 81).toNat / 3) 0

noncomputable def criticalPotential (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((criticalPotentialCoeff n : ℝ) / 10 ^ 7 * ((n : ℝ) - 1) ^ (1 / 4 : ℝ))

/-- The coefficient table is positive and uniformly bounded in every class. -/
theorem criticalPotentialCoeff_bounds (n : ℤ) :
    192598 ≤ criticalPotentialCoeff n ∧ criticalPotentialCoeff n ≤ 1466124 := by
  let i := (n % 81).toNat / 3
  have hn₀ : 0 ≤ n % 81 := Int.emod_nonneg _ (by decide)
  have hn₁ : n % 81 < 81 := Int.emod_lt_of_pos _ (by decide)
  have hi : i < 27 := by dsimp [i]; omega
  have htable (j : ℕ) (hj : j < 27) :
      192598 ≤ reflectedCoefficients.getD j 0 ∧ reflectedCoefficients.getD j 0 ≤ 1466124 := by
    interval_cases j <;> decide +kernel
  exact htable i hi

theorem criticalPotential_pos {n : ℤ} (hn : 4 ≤ n) : 0 < criticalPotential n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < criticalPotentialCoeff n := by
    exact (by decide : 0 < 192598).trans_le (criticalPotentialCoeff_bounds n).1
  have hc' : (0 : ℝ) < criticalPotentialCoeff n := by exact_mod_cast hc
  unfold criticalPotential
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)

theorem criticalPotential_mono_in_class {r n : ℤ}
    (hr : 4 ≤ r) (hrn : r ≤ n) (hclass : r ≡ n [ZMOD 81]) :
    criticalPotential r ≤ criticalPotential n := by
  have hc : criticalPotentialCoeff r = criticalPotentialCoeff n := by
    unfold criticalPotentialCoeff
    rw [hclass.eq]
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  unfold criticalPotential
  apply ENNReal.ofReal_le_ofReal
  rw [hc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by positivity)

theorem gridBound_le_criticalPotential {n : ℤ} {upper scale : ℕ}
    (hn : 1 ≤ n) (hscale : 0 < scale)
    (h : upper ^ 4 * (10 ^ 7) ^ 4 ≤
      criticalPotentialCoeff n ^ 4 * (n - 1).toNat * scale ^ 4) :
    (upper : ℝ≥0∞) / scale ≤ criticalPotential n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) < scale := by exact_mod_cast hscale
  have hN : (((n - 1).toNat : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hh := Int.toNat_of_nonneg (by omega : 0 ≤ n - 1)
    exact_mod_cast hh
  have hh : (upper : ℝ) ^ 4 * (10 ^ 7) ^ 4 ≤
      (criticalPotentialCoeff n : ℝ) ^ 4 * (((n - 1).toNat : ℕ) : ℝ) * (scale : ℝ) ^ 4 := by
    exact_mod_cast h
  have hroot : (((n : ℝ) - 1) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) - 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ (n : ℝ) - 1)]
    norm_num
  have hdiv :
      (upper : ℝ) / scale ≤ (criticalPotentialCoeff n : ℝ) / 10 ^ 7 *
        ((n : ℝ) - 1) ^ (1 / 4 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hnR) _))
    rw [div_pow, mul_pow, div_pow, hroot]
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff₀ (pow_pos hs _) (by norm_num)).mpr (by simpa only [hN] using hh)
  have he : ENNReal.ofReal ((upper : ℝ) / scale) = (upper : ℝ≥0∞) / scale := by
    rw [ENNReal.ofReal_div_of_pos hs]
    simp
  rw [← he, criticalPotential]
  exact ENNReal.ofReal_le_ofReal hdiv

#print axioms criticalPotentialCoeff_bounds
#print axioms criticalPotential_pos
#print axioms criticalPotential_mono_in_class
#print axioms gridBound_le_criticalPotential

end CollatzShadowing.LogFloor
