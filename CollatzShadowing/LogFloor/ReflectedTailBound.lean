/-
Source: PROOF_EN.md §1, geometric remainder of the reflected potential.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GapPotential
import CollatzShadowing.LogFloor.ReflectedRows

open scoped ENNReal

namespace CollatzShadowing.LogFloor

theorem reflected_child_affine (j : ℕ) {n : ℤ} (hn : InReflectedDomain n) :
    3 * reflectedChild j n = 2 ^ (2 * j + 1) * n + 1 := by
  have hp (i : ℕ) : (2 : ℤ) ^ (2 * i) ≡ 1 [ZMOD 3] := by
    have h : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
    simpa [pow_mul] using h.pow i
  have hh : ((2 : ℤ) ^ (2 * j + 1) * n) % 3 = 2 := by
    rw [pow_succ, mul_assoc, ((hp j).mul_right (2 * n)).eq, one_mul]
    have := hn.2
    omega
  unfold reflectedChild
  omega

/-- Child residues modulo 81 depend only on the parent residue modulo 243. -/
theorem reflected_child_modEq (j : ℕ) {r n : ℤ} (h : r ≡ n [ZMOD 243]) :
    reflectedChild j r ≡ reflectedChild j n [ZMOD 81] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  apply Int.modEq_iff_add_fac.mpr
  use (2 : ℤ) ^ (2 * j + 1) * t
  unfold reflectedChild
  conv_lhs => rw [ht]
  rw [show (2 : ℤ) ^ (2 * j + 1) * (r + 243 * t) + 1 =
    (2 : ℤ) ^ (2 * j + 1) * r + 1 + 3 * (81 * (2 ^ (2 * j + 1) * t)) by ring]
  rw [Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]

theorem reflected_child_height {n : ℤ} (hn : InReflectedDomain n)
    (j : ℕ) (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) :
    (0 : ℝ) ≤ ((u * reflectedChild j n : ℤ) : ℝ) - 1 ∧
      ((u * reflectedChild j n : ℤ) : ℝ) - 1 ≤ (2 : ℝ) ^ (2 * j + 1) * ((n : ℝ) - 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn.1
  have huR₁ : (1 : ℝ) ≤ u := by exact_mod_cast hu₁
  have huR₂ : (u : ℝ) ≤ 2 := by exact_mod_cast hu₂
  let a := (2 : ℝ) ^ (2 * j + 1)
  have ha : 2 ≤ a := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * j + 1)
  have hm : 3 * (reflectedChild j n : ℝ) = a * (n : ℝ) + 1 := by
    have hh := congrArg (fun x : ℤ => (x : ℝ)) (reflected_child_affine j hn)
    push_cast at hh
    exact hh
  have hm₁ : (1 : ℝ) ≤ reflectedChild j n := by
    nlinarith only [hm, mul_nonneg (by linarith : 0 ≤ a - 2)
      (by linarith : (0 : ℝ) ≤ n), hnR]
  push_cast
  constructor
  · nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ u - 1)
      (by linarith : (0 : ℝ) ≤ reflectedChild j n), hm₁]
  · have hh := mul_le_mul_of_nonneg_right huR₂ (by linarith : (0 : ℝ) ≤ reflectedChild j n)
    change (u : ℝ) * (reflectedChild j n : ℝ) - 1 ≤ a * ((n : ℝ) - 1)
    nlinarith only [hh, hm, mul_nonneg (by linarith : 0 ≤ a)
      (by linarith : (0 : ℝ) ≤ n - 3)]

private theorem root_pow_le (e : ℕ) :
    ((2 : ℝ) ^ e) ^ (1 / 4 : ℝ) ≤ (6 / 5 : ℝ) ^ e := by
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ e)]
  norm_num
  rw [← pow_mul, Nat.mul_comm e 4, pow_mul]
  exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ (4 : ℕ)) e

/-- Each child contributes at most an explicit geometric multiple of the parent potential. -/
theorem reflected_child_potential_bound {n : ℤ} (hn : InReflectedDomain n)
    (j : ℕ) (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) :
    criticalPotential (u * reflectedChild j n) ≤
      ENNReal.ofReal ((1466124 / 192598 : ℝ) * (6 / 5 : ℝ) ^ (2 * j + 1)) *
        criticalPotential n := by
  let m := u * reflectedChild j n
  let e := 2 * j + 1
  have hm := reflected_child_height hn j u hu₁ hu₂
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn.1
  have hn₁ : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hcM : (criticalPotentialCoeff m : ℝ) ≤ 1466124 := by
    exact_mod_cast (criticalPotentialCoeff_bounds m).2
  have hcm : (192598 : ℝ) ≤ criticalPotentialCoeff n := by
    exact_mod_cast (criticalPotentialCoeff_bounds n).1
  have hcoeff : (criticalPotentialCoeff m : ℝ) / 10 ^ 7 ≤
      (1466124 / 192598 : ℝ) * ((criticalPotentialCoeff n : ℝ) / 10 ^ 7) := by
    calc
      _ ≤ (1466124 : ℝ) / 10 ^ 7 := div_le_div_of_nonneg_right hcM (by norm_num)
      _ = (1466124 / 192598 : ℝ) * (192598 / 10 ^ 7) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcm (by norm_num))
        (by norm_num)
  have hroot :
      ((m : ℝ) - 1) ^ (1 / 4 : ℝ) ≤ (6 / 5 : ℝ) ^ e * ((n : ℝ) - 1) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ ((2 : ℝ) ^ e * ((n : ℝ) - 1)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hm.1 hm.2 (by norm_num)
      _ = ((2 : ℝ) ^ e) ^ (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by positivity) hn₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (root_pow_le e) (Real.rpow_nonneg hn₁ _)
  unfold criticalPotential
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((1466124 / 192598 : ℝ) * ((criticalPotentialCoeff n : ℝ) / 10 ^ 7)) *
          ((6 / 5 : ℝ) ^ e * ((n : ℝ) - 1) ^ (1 / 4 : ℝ)) :=
      mul_le_mul hcoeff hroot (Real.rpow_nonneg hm.1 _) (by positivity)
    _ = _ := by dsimp [e]; ring

noncomputable def criticalReflectedTerm (n : ℤ) (j : ℕ) : ℝ≥0∞ :=
  let m := reflectedChild j n
  let z : ℝ≥0∞ := (103 : ℝ≥0∞) / 200
  if m % 3 = 1 then z ^ (2 * j) * criticalPotential m
  else if m % 3 = 2 then z ^ (2 * j + 1) * criticalPotential (2 * m)
  else 0

noncomputable def reflectedRemainder : ℝ :=
  (1466124 / 192598 : ℝ) * (6 / 5) * (309 / 500) ^ (80 : ℕ) / (1 - 309 / 500)

private theorem critical_term_tail_term {n : ℤ} (hn : InReflectedDomain n) (i : ℕ) :
    criticalReflectedTerm n (40 + i) ≤
      ENNReal.ofReal ((1466124 / 192598 : ℝ) * (6 / 5) * (309 / 500) ^ (80 : ℕ) *
        (309 / 500) ^ i) * criticalPotential n := by
  let j := 40 + i
  let m := reflectedChild j n
  let z : ℝ≥0∞ := (103 : ℝ≥0∞) / 200
  have hz : z = ENNReal.ofReal (103 / 200 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [z]
  have hz₁ : z ≤ 1 := by rw [hz, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hc (u : ℤ) (hu₁ : 1 ≤ u) (hu₂ : u ≤ 2) :
      z ^ (2 * j) * criticalPotential (u * m) ≤
        ENNReal.ofReal ((1466124 / 192598 : ℝ) * (6 / 5) * (309 / 500) ^ (80 : ℕ) *
          (309 / 500) ^ i) * criticalPotential n := by
    have hh := reflected_child_potential_bound hn j u hu₁ hu₂
    apply (mul_le_mul_right hh (z ^ (2 * j))).trans
    rw [← mul_assoc, hz, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ, show (103 / 200 : ℝ) ^ (2 * j) *
      (1466124 / 192598 * ((6 / 5 : ℝ) ^ (2 * j) * (6 / 5))) =
      (1466124 / 192598 : ℝ) * (6 / 5) *
        ((103 / 200 : ℝ) ^ (2 * j) * (6 / 5 : ℝ) ^ (2 * j)) by ring,
      ← mul_pow, show (103 / 200 : ℝ) * (6 / 5) = 309 / 500 by norm_num,
      show 2 * j = 80 + 2 * i by dsimp [j]; omega, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 309 / 500) (by norm_num) (by omega)) (by positivity)
  change (if m % 3 = 1 then z ^ (2 * j) * criticalPotential m
    else if m % 3 = 2 then z ^ (2 * j + 1) * criticalPotential (2 * m)
    else 0) ≤ _
  split_ifs
  · simpa only [one_mul] using hc 1 (by decide) (by decide)
  · rw [pow_succ]
    exact (mul_le_mul_left (mul_le_of_le_one_right' hz₁) _).trans (hc 2 (by decide) (by decide))
  · exact zero_le _

/-- The terms with exponent at least 81 obey the explicit geometric remainder. -/
theorem critical_reflected_tail_bound {n : ℤ} (hn : InReflectedDomain n) :
    (∑' i : ℕ, criticalReflectedTerm n (40 + i)) ≤
      ENNReal.ofReal reflectedRemainder * criticalPotential n := by
  let c : ℝ := (1466124 / 192598 : ℝ) * (6 / 5) * (309 / 500) ^ (80 : ℕ)
  let q : ℝ := 309 / 500
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hq : 0 ≤ q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  calc
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (c * q ^ i) * criticalPotential n :=
      ENNReal.tsum_le_tsum (critical_term_tail_term hn)
    _ = (∑' i : ℕ, ENNReal.ofReal (c * q ^ i)) * criticalPotential n :=
      ENNReal.tsum_mul_right
    _ = ENNReal.ofReal reflectedRemainder * criticalPotential n := by
      congr 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq hq₁).mul_left c), tsum_mul_left,
        tsum_geometric_of_lt_one hq hq₁, ← div_eq_mul_inv]
      rfl

#print axioms reflected_child_affine
#print axioms reflected_child_modEq
#print axioms reflected_child_potential_bound
#print axioms critical_reflected_tail_bound

end CollatzShadowing.LogFloor
