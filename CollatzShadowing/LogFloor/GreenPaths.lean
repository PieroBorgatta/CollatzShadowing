/-
Source: PROOF_EN.md §3, passing from the path estimate (8) to the row envelope.
This module treats each path and each depth separately.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Green
import CollatzShadowing.LogFloor.RowMaximum
import CollatzShadowing.LogFloor.Tail

open scoped ENNReal NNReal

namespace CollatzShadowing.LogFloor

private theorem parent_affine_of_admissible {e y : ℕ} (h : Admissible e y) :
    3 * parent e y + 1 = 2 ^ e * y := by
  have hm := h.1
  unfold parent
  omega

private theorem total_eq_head {k : ℕ} (w : InverseWord (k + 1)) :
    wordTotal w = w 0 + 1 + wordTotal (Fin.tail w) := by
  unfold wordTotal
  exact Fin.sum_univ_succ _

/-- The extra exponents in the forward trace of a certified inverse word. -/
def forwardExtra (x i : ℕ) : ℕ := syracuseExponent ((S^[i]) x) - 1

theorem inverse_word_forward_trace {k y x : ℕ} (hy : IsUnitOdd y) (w : InverseWord k)
    (hx : sourceOf k w y = some x) :
    (∀ i < k, 3 * ((S^[i]) x) + 1 = 2 ^ (forwardExtra x i + 1) * ((S^[i + 1]) x)) ∧
      (∑ i ∈ Finset.range k, forwardExtra x i) = wordTotal w - k := by
  induction k generalizing y x with
  | zero => simp [wordTotal]
  | succ k ih =>
      rw [sourceOf] at hx
      split_ifs at hx with ha
      have hh := parent_affine_of_admissible ha
      have hodd : Odd y := ⟨y / 2, by have := hy.1; omega⟩
      obtain ⟨_, _, he, hstep⟩ := actual_connector (by omega) hodd hh
      have hend := sourceOf_exact ha.2 (Fin.tail w) hx
      obtain ⟨ht, htSum⟩ := ih ha.2 (Fin.tail w) hx
      have hshift : forwardExtra x k = w 0 := by
        unfold forwardExtra
        rw [hend, he]
        omega
      constructor
      · intro i hi
        by_cases hi' : i < k
        · exact ht i hi'
        · have hieq : i = k := by omega
          subst i
          rw [Function.iterate_succ_apply', hend, hstep, hshift]
          exact hh
      · rw [Finset.sum_range_succ, htSum, hshift, total_eq_head]
        have := wordTotal_ge (Fin.tail w)
        omega

theorem K_const_mul (b : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (y : ℕ) :
    K (fun x => b * f x) y = b * K f y := by
  unfold K
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro e
  unfold KTerm
  split_ifs
  · exact mul_left_comm _ _ _
  · exact (mul_zero b).symm

theorem discounted_iter_apply (f : ℕ → ℝ≥0∞) (k y : ℕ) :
    (discountedK^[k]) f y = (2 / 3 : ℝ≥0∞) ^ k * depthApply f k y := by
  induction k generalizing y with
  | zero => simp [depthApply]
  | succ k ih =>
      rw [Function.iterate_succ_apply', depthApply, discountedK, pow_succ']
      rw [show (discountedK^[k]) f = fun x => (2 / 3 : ℝ≥0∞) ^ k * depthApply f k x
        from funext ih, K_const_mul, mul_assoc]

private theorem normalized_factor {d k : ℕ} (hk : k ≤ d) :
    (2 / 3 : ℝ≥0∞) ^ k * (3 ^ k / 2 ^ d) = ((2 : ℝ≥0∞)⁻¹) ^ (d - k) := by
  have h₃ : (2 / 3 : ℝ≥0∞) * 3 = 2 := by
    rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  have hdiv : (2 : ℝ≥0∞) ^ k / 2 ^ d = ((2 : ℝ≥0∞)⁻¹) ^ (d - k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hh := ENNReal.mul_div_mul_left (1 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ j)
      (c := (2 : ℝ≥0∞) ^ k) (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by simp))
    simpa [pow_add, one_div, ENNReal.inv_pow] using hh
  calc
    _ = (3 ^ k / 2 ^ d) * (2 / 3 : ℝ≥0∞) ^ k := mul_comm _ _
    _ = (3 ^ k * (2 / 3 : ℝ≥0∞) ^ k) / 2 ^ d := ENNReal.mul_div_right_comm.symm
    _ = _ := by rw [← mul_pow, mul_comm (3 : ℝ≥0∞), h₃, hdiv]

noncomputable def discountedPathTerm (f : ℕ → ℝ≥0∞) {k : ℕ} (w : InverseWord k)
    (y : ℕ) : ℝ≥0∞ :=
  match sourceOf k w y with
  | none => 0
  | some x => ((2 : ℝ≥0∞)⁻¹) ^ (wordTotal w - k) * f x

theorem discounted_depth_eq_tsum (f : ℕ → ℝ≥0∞) (k y : ℕ) :
    (discountedK^[k]) f y = ∑' w : InverseWord k, discountedPathTerm f w y := by
  rw [discounted_iter_apply, depthApply_eq_sum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro w
  unfold pathTerm discountedPathTerm
  cases hx : sourceOf k w y with
  | none => simp
  | some x => rw [← mul_assoc, normalized_factor (wordTotal_ge w)]

noncomputable def pathMass (z : ℝ≥0∞) {k : ℕ} (w : InverseWord k) (y : ℕ) : ℝ≥0∞ :=
  match sourceOf k w y with
  | none => 0
  | some _ => z ^ (wordTotal w - k)

/-- All legal integer inverse words occur in the corresponding residue row. -/
theorem pathMass_le_row (z : ℝ≥0∞) (k y : ℕ) :
    (∑' w : InverseWord k, pathMass z w y) ≤ row z k (y : ℤ) := by
  induction k generalizing y with
  | zero =>
      haveI : Unique (InverseWord 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
      simp [pathMass, row, sourceOf, wordTotal]
  | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod', row]
      apply ENNReal.tsum_le_tsum
      intro e
      change (∑' w : InverseWord k, pathMass z (Fin.cons e w) y) ≤ _
      by_cases ha : Admissible (e + 1) y
      · have htest : (2 ^ (e + 1) * (y : ℤ)) % 3 = 1 := by exact_mod_cast ha.1
        have hpar : invEdge (e + 1) (y : ℤ) = (parent (e + 1) y : ℤ) := by
          have h : 3 * (parent (e + 1) y : ℤ) + 1 = 2 ^ (e + 1) * (y : ℤ) := by
            exact_mod_cast parent_affine_of_admissible ha
          unfold invEdge
          omega
        rw [if_pos htest, hpar]
        refine le_trans ?_ (mul_le_mul_right (ih _) _)
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro w
        unfold pathMass
        rw [sourceOf, Fin.cons_zero, Fin.tail_cons, if_pos ha, total_eq_head,
          Fin.cons_zero, Fin.tail_cons]
        split
        · simp
        · have h := wordTotal_ge w
          rw [show e + 1 + wordTotal w - (k + 1) = e + (wordTotal w - k) by omega, pow_add]
      · have hz : (∑' w : InverseWord k, pathMass z (Fin.cons e w) y) = 0 := by
          apply ENNReal.tsum_eq_zero.mpr
          intro w
          simp [pathMass, sourceOf, ha]
        rw [hz]
        exact zero_le _

noncomputable def logFloorPower (σ : ℝ) (x : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 + Real.log ((x : ℝ) + 1))⁻¹) ^ σ)

noncomputable def depthLength (y : ℕ) : ℝ := Real.log ((y : ℝ) + 1) / Real.log (3 / 2)

noncomputable def depthRemaining (k y : ℕ) : ℝ :=
  if (k : ℝ) ≤ depthLength y then depthLength y - k + 1 else 1

noncomputable def depthUpper (σ : ℝ) (k y : ℕ) : ℝ :=
  (4 : ℝ) ^ σ / (depthLength y ^ criticalTheta * depthRemaining k y ^ (σ - criticalTheta))

theorem discounted_depth_le {σ : ℝ} (hσ : 1 ≤ σ) (k y : ℕ) (hy : IsUnitOdd y)
    (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    (discountedK^[k]) (logFloorPower σ) y ≤ (5 / 3 : ℝ≥0∞) * ENNReal.ofReal (depthUpper σ k y) := by
  let z : ℝ≥0∞ := 103 / 200
  rw [discounted_depth_eq_tsum]
  have hsum : (∑' w : InverseWord k, pathMass z w y * ENNReal.ofReal (depthUpper σ k y)) ≤
      (5 / 3 : ℝ≥0∞) * ENNReal.ofReal (depthUpper σ k y) := by
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left
      ((pathMass_le_row z k y).trans (critical_row_lt_five_thirds hgap k y).le) _
  refine (ENNReal.tsum_le_tsum ?_).trans hsum
  intro w
  unfold discountedPathTerm pathMass
  cases hx : sourceOf k w y with
  | none => simp
  | some x =>
      obtain ⟨hforward, htotal⟩ := inverse_word_forward_trace hy w hx
      have hend := sourceOf_exact hy w hx
      have hyp : 0 < (S^[k]) x := by rw [hend]; have := hy.1; omega
      have h := critical_path_floor (fun i => (S^[i]) x) (forwardExtra x) k hyp hforward hσ
      simp only [Function.iterate_zero_apply, htotal, hend] at h
      change ((1 + Real.log ((x : ℝ) + 1))⁻¹) ^ σ / (103 / 100 : ℝ) ^ (wordTotal w - k) ≤
        depthUpper σ k y at h
      have hreal :
          ((2 : ℝ)⁻¹) ^ (wordTotal w - k) * ((1 + Real.log ((x : ℝ) + 1))⁻¹) ^ σ ≤
            (103 / 200 : ℝ) ^ (wordTotal w - k) * depthUpper σ k y := by
        have hh := (div_le_iff₀ (by positivity : 0 < (103 / 100 : ℝ) ^ (wordTotal w - k))).mp h
        calc
          _ ≤ ((2 : ℝ)⁻¹) ^ (wordTotal w - k) *
              (depthUpper σ k y * (103 / 100 : ℝ) ^ (wordTotal w - k)) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = (((2 : ℝ)⁻¹) ^ (wordTotal w - k) * (103 / 100 : ℝ) ^ (wordTotal w - k)) *
              depthUpper σ k y := by ring
          _ = _ := by rw [← mul_pow]; norm_num
      have hENN := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)] at hENN
      have hhalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
      have hz : ENNReal.ofReal (103 / 200 : ℝ) = z := by
        dsimp [z]
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hhalf, hz] at hENN
      exact hENN

#print axioms inverse_word_forward_trace
#print axioms K_const_mul
#print axioms discounted_iter_apply
#print axioms discounted_depth_eq_tsum
#print axioms pathMass_le_row
#print axioms discounted_depth_le

end CollatzShadowing.LogFloor
