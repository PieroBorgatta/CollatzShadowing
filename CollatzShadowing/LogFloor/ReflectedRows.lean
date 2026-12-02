/-
Source: PROOF_EN.md §1, the reflected Mahler–Weaver recurrence and
the geometric tail following formula (3).
The initial envelope and the two operator estimates are hypotheses.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Rows
import Mathlib.Tactic.Positivity

open scoped ENNReal

namespace CollatzShadowing.LogFloor

def reflectedChild (j : ℕ) (n : ℤ) : ℤ := (2 ^ (2 * j + 1) * n + 1) / 3

def InReflectedDomain (n : ℤ) : Prop := 4 ≤ n ∧ n % 3 = 1

noncomputable def reflectedK (z : ℝ≥0∞) (V : ℤ → ℝ≥0∞) (n : ℤ) : ℝ≥0∞ :=
  ∑' j : ℕ, let m := reflectedChild j n
    if m % 3 = 1 then z ^ (2 * j) * V m
    else if m % 3 = 2 then z ^ (2 * j + 1) * V (2 * m)
    else 0

private theorem two_pow_even_residue (j : ℕ) : (2 : ℤ) ^ (2 * j) ≡ 1 [ZMOD 3] := by
  have h : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
  simpa [pow_mul] using h.pow j

theorem reflected_row_step (z : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) {n : ℤ}
    (hn : n % 3 = 1) :
    row z (k + 1) (-n) = reflectedK z (fun m => row z k (-m)) n := by
  rw [row, ← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  have he (j : ℕ) : ((2 : ℤ) ^ (2 * j + 1) * -n) % 3 = 1 := by
    rw [pow_succ, mul_assoc, ((two_pow_even_residue j).mul_right (2 * -n)).eq, one_mul]
    omega
  have ho (j : ℕ) : ((2 : ℤ) ^ (2 * j + 1 + 1) * -n) % 3 ≠ 1 := by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      ((two_pow_even_residue (j + 1)).mul_right (-n)).eq, one_mul]
    omega
  simp only [he, if_true, ho, if_false, tsum_zero, add_zero, reflectedK]
  apply tsum_congr
  intro j
  let m := reflectedChild j n
  have hm : invEdge (2 * j + 1) (-n) = -m := by
    have hh := he j
    rw [mul_neg] at hh
    unfold invEdge
    dsimp [m, reflectedChild]
    rw [mul_neg]
    omega
  rw [hm]
  change z ^ (2 * j) * row z k (-m) =
    if m % 3 = 1 then z ^ (2 * j) * row z k (-m)
    else if m % 3 = 2 then z ^ (2 * j + 1) * row z k (-(2 * m))
    else 0
  split_ifs with h₁ h₂
  · rfl
  · rw [row_class_one z hk (y := -m) (by omega), pow_succ, mul_assoc, mul_neg]
  · have hdiv : 3 ∣ -m := Int.dvd_of_emod_eq_zero (by omega)
    rw [row_zero_of_three_dvd z hk hdiv, mul_zero]

private theorem reflected_child_ge_three {n : ℤ} (hn : InReflectedDomain n) (j : ℕ) :
    3 ≤ reflectedChild j n := by
  have hp : (2 : ℤ) ≤ 2 ^ (2 * j + 1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℤ)) (by omega : 1 ≤ 2 * j + 1)
  have hh := mul_le_mul_of_nonneg_right hp (by have := hn.1; omega : 0 ≤ n)
  unfold reflectedChild
  have := hn.1
  omega

theorem reflectedK_mono_on {V W : ℤ → ℝ≥0∞} (z : ℝ≥0∞)
    (h : ∀ n, InReflectedDomain n → V n ≤ W n) {n : ℤ} (hn : InReflectedDomain n) :
    reflectedK z V n ≤ reflectedK z W n := by
  unfold reflectedK
  apply ENNReal.tsum_le_tsum
  intro j
  let m := reflectedChild j n
  have hm : 3 ≤ m := reflected_child_ge_three hn j
  change (if m % 3 = 1 then z ^ (2 * j) * V m
    else if m % 3 = 2 then z ^ (2 * j + 1) * V (2 * m) else 0) ≤
    if m % 3 = 1 then z ^ (2 * j) * W m
    else if m % 3 = 2 then z ^ (2 * j + 1) * W (2 * m) else 0
  split_ifs with h₁ h₂
  · exact mul_le_mul_right (h _ ⟨by omega, h₁⟩) _
  · exact mul_le_mul_right (h _ ⟨by omega, by omega⟩) _
  · exact le_rfl

theorem reflectedK_const_mul (z a : ℝ≥0∞) (V : ℤ → ℝ≥0∞) (n : ℤ) :
    reflectedK z (fun m => a * V m) n = a * reflectedK z V n := by
  unfold reflectedK
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  dsimp only
  split_ifs
  · exact mul_left_comm _ _ _
  · exact mul_left_comm _ _ _
  · exact (mul_zero _).symm

/-- The reflected supersolution gives the full infinite geometric tail at -4. -/
theorem reflected_geometric_tail (z r b : ℝ≥0∞) (V : ℤ → ℝ≥0∞)
    (initial : ∀ n, InReflectedDomain n → row z 10 (-n) ≤ V n)
    (rate : ∀ n, InReflectedDomain n → reflectedK z V n ≤ r * V n)
    (at_four : reflectedK z V 4 ≤ b) (j : ℕ) :
    row z (j + 11) (-4) ≤ b * r ^ j := by
  have hcontrol (j : ℕ) : ∀ n, InReflectedDomain n → row z (j + 10) (-n) ≤ r ^ j * V n := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
        intro n hn
        rw [show j + 1 + 10 = j + 10 + 1 by omega,
          reflected_row_step z (by omega : 1 ≤ j + 10) hn.2]
        calc
          _ ≤ reflectedK z (fun m => r ^ j * V m) n := reflectedK_mono_on z ih hn
          _ = r ^ j * reflectedK z V n := reflectedK_const_mul z _ V n
          _ ≤ r ^ j * (r * V n) := mul_le_mul_right (rate n hn) _
          _ = _ := by rw [pow_succ, mul_assoc]
  have hf : InReflectedDomain 4 := ⟨by decide, by decide⟩
  rw [show j + 11 = j + 10 + 1 by omega, reflected_row_step z (by omega : 1 ≤ j + 10) hf.2]
  calc
    _ ≤ reflectedK z (fun m => r ^ j * V m) 4 := reflectedK_mono_on z (hcontrol j) hf
    _ = r ^ j * reflectedK z V 4 := reflectedK_const_mul z _ V 4
    _ ≤ r ^ j * b := mul_le_mul_right at_four _
    _ = _ := mul_comm _ _

#print axioms reflected_row_step
#print axioms reflectedK_mono_on
#print axioms reflectedK_const_mul
#print axioms reflected_geometric_tail

end CollatzShadowing.LogFloor
