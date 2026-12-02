/-
Source: PROOF_EN.md §1, reducing reflected potential estimates to least representatives.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GapCertificate
import CollatzShadowing.LogFloor.ReflectedTailBound
import Mathlib.Tactic.FieldSimp

open scoped ENNReal

namespace CollatzShadowing.LogFloor

noncomputable def reflectedHeightRatio (n : ℤ) (j : ℕ) (u : ℤ) : ℝ :=
  ((((u * reflectedChild j n : ℤ) : ℝ) - 1) / ((n : ℝ) - 1))

noncomputable def criticalNormalizedPiece (n : ℤ) (j : ℕ) (u : ℤ) (tick : ℕ) : ℝ :=
  (103 / 200 : ℝ) ^ tick *
    ((criticalPotentialCoeff (u * reflectedChild j n) : ℝ) /
      (criticalPotentialCoeff n : ℝ)) * (reflectedHeightRatio n j u) ^ (1 / 4 : ℝ)

noncomputable def criticalNormalizedTerm (n : ℤ) (j : ℕ) : ℝ :=
  let m := reflectedChild j n
  if m % 3 = 1 then criticalNormalizedPiece n j 1 (2 * j)
  else if m % 3 = 2 then criticalNormalizedPiece n j 2 (2 * j + 1)
  else 0

private theorem height_ratio_nonneg {n : ℤ} (hn : InReflectedDomain n)
    (j : ℕ) (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) :
    0 ≤ reflectedHeightRatio n j u := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn.1
  exact div_nonneg (reflected_child_height hn j u hu₁ hu₂).1 (by linarith)

theorem criticalNormalizedTerm_nonneg {n : ℤ} (hn : InReflectedDomain n) (j : ℕ) :
    0 ≤ criticalNormalizedTerm n j := by
  have h (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) (tick : ℕ) :
      0 ≤ criticalNormalizedPiece n j u tick := by
    have := height_ratio_nonneg hn j u hu₁ hu₂
    unfold criticalNormalizedPiece
    positivity
  unfold criticalNormalizedTerm
  dsimp only
  split_ifs
  · exact h 1 (by decide) (by decide) _
  · exact h 2 (by decide) (by decide) _
  · exact le_rfl

private theorem real_child_formula (j : ℕ) {n : ℤ} (hn : InReflectedDomain n) :
    (reflectedChild j n : ℝ) = ((2 : ℝ) ^ (2 * j + 1) * (n : ℝ) + 1) / 3 := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (reflected_child_affine j hn)
  push_cast at h
  linarith

theorem reflected_height_ratio_mono {r n : ℤ} (hr : InReflectedDomain r)
    (hn : InReflectedDomain n) (hrn : r ≤ n) (j : ℕ) (u : ℤ) (hu : 1 ≤ u) :
    reflectedHeightRatio n j u ≤ reflectedHeightRatio r j u := by
  have hrR : (4 : ℝ) ≤ r := by exact_mod_cast hr.1
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have ha : (2 : ℝ) ≤ 2 ^ (2 * j + 1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * j + 1)
  unfold reflectedHeightRatio
  push_cast
  rw [real_child_formula j hn, real_child_formula j hr]
  simpa only [mul_div_assoc] using
    (reflected_height_ratio_le ha huR (by linarith : (1 : ℝ) < r) hrnR)

private theorem coefficient_eq_of_modEq {r n : ℤ} (h : r ≡ n [ZMOD 81]) :
    criticalPotentialCoeff r = criticalPotentialCoeff n := by
  unfold criticalPotentialCoeff
  rw [h.eq]

/-- Every normalized term is largest at the least representative of its class. -/
theorem criticalNormalizedTerm_le_of_modEq {r n : ℤ}
    (hr : InReflectedDomain r) (hn : InReflectedDomain n)
    (hrn : r ≤ n) (h : r ≡ n [ZMOD 243]) (j : ℕ) :
    criticalNormalizedTerm n j ≤ criticalNormalizedTerm r j := by
  have hm := reflected_child_modEq j h
  have hclass := (hm.of_dvd (by decide : (3 : ℤ) ∣ 81)).eq
  have hc := coefficient_eq_of_modEq (h.of_dvd (by decide : (81 : ℤ) ∣ 243))
  have hpiece (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) (tick : ℕ) :
      criticalNormalizedPiece n j u tick ≤ criticalNormalizedPiece r j u tick := by
    have hcc := coefficient_eq_of_modEq (hm.mul_left u)
    unfold criticalNormalizedPiece
    rw [← hcc, ← hc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (height_ratio_nonneg hn j u hu₁ hu₂)
        (reflected_height_ratio_mono hr hn hrn j u hu₁) (by norm_num)) (by positivity)
  unfold criticalNormalizedTerm
  dsimp only
  rw [← hclass]
  split_ifs
  · exact hpiece 1 (by decide) (by decide) _
  · exact hpiece 2 (by decide) (by decide) _
  · exact le_rfl

/-- Recover the unnormalized operator summand from the relative-height term. -/
theorem criticalReflectedTerm_eq_normalized {n : ℤ} (hn : InReflectedDomain n) (j : ℕ) :
    criticalReflectedTerm n j =
      ENNReal.ofReal (criticalNormalizedTerm n j) * criticalPotential n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn.1
  have hn₁ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hc : (0 : ℝ) < criticalPotentialCoeff n := by
    exact_mod_cast (by
      have hh := (criticalPotentialCoeff_bounds n).1
      omega : 0 < criticalPotentialCoeff n)
  have hz : (103 / 200 : ℝ≥0∞) = ENNReal.ofReal (103 / 200 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hpiece (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) (tick : ℕ) :
      (103 / 200 : ℝ≥0∞) ^ tick * criticalPotential (u * reflectedChild j n) =
        ENNReal.ofReal (criticalNormalizedPiece n j u tick) * criticalPotential n := by
    have hh := height_ratio_nonneg hn j u hu₁ hu₂
    have he : reflectedHeightRatio n j u * ((n : ℝ) - 1) =
        ((u * reflectedChild j n : ℤ) : ℝ) - 1 := by
      unfold reflectedHeightRatio
      field_simp
    unfold criticalPotential
    rw [hz, ← ENNReal.ofReal_pow (by norm_num)]
    unfold criticalNormalizedPiece
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← he, Real.mul_rpow hh hn₁.le]
    field_simp
    <;> ring
  unfold criticalReflectedTerm criticalNormalizedTerm
  dsimp only
  split_ifs
  · simpa only [one_mul] using hpiece 1 (by decide) (by decide) _
  · exact hpiece 2 (by decide) (by decide) _
  · simp

theorem critical_reflected_le_of_trunc {n : ℤ} (hn : InReflectedDomain n) :
    reflectedK (103 / 200) criticalPotential n ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range 40, criticalNormalizedTerm n j) +
        reflectedRemainder) * criticalPotential n := by
  let f := criticalReflectedTerm n
  have hs : Summable (fun i : ℕ => f (i + 40)) := ENNReal.summable
  change (∑' j, f j) ≤ _
  rw [← hs.sum_add_tsum_nat_add' (f := f) (k := 40)]
  have hhead : (∑ j ∈ Finset.range 40, f j) =
      ENNReal.ofReal (∑ j ∈ Finset.range 40, criticalNormalizedTerm n j) *
        criticalPotential n := by
    simp only [f, criticalReflectedTerm_eq_normalized hn, ← Finset.sum_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => criticalNormalizedTerm_nonneg hn j)]
  rw [hhead]
  have htail := critical_reflected_tail_bound hn
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => criticalNormalizedTerm_nonneg hn j)
    (by unfold reflectedRemainder; positivity), add_mul]
  exact add_le_add_right (by simpa only [f, Nat.add_comm] using htail) _

#print axioms criticalNormalizedTerm_nonneg
#print axioms reflected_height_ratio_mono
#print axioms criticalNormalizedTerm_le_of_modEq
#print axioms criticalReflectedTerm_eq_normalized
#print axioms critical_reflected_le_of_trunc

end CollatzShadowing.LogFloor
