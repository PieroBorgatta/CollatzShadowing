/-
Source: PROOF_EN.md §1, reducing the integer recurrence to class-two rows.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GridTransfer

namespace CollatzShadowing.LogFloor

/-- Class zero vanishes. Class one is the rounded tilt of its class-two double. -/
def sparseGrid (table : ℕ → ℕ → ℕ) (scale : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => scale
  | k + 1, y =>
      if y % 3 = 2 then table (k + 1) (y / 3)
      else if y % 3 = 1 then
        (103 * table (k + 1) (((2 * y) % 3 ^ (k + 1)) / 3) + 199) / 200
      else 0

def GridStepAt (grid : ℕ → ℕ → ℕ) (j i : ℕ) : Prop :=
  (if i % 3 = 2 then 200 * grid j (((2 * i - 1) / 3) % 3 ^ j) else 0) +
    103 * grid (j + 1) ((2 * i) % 3 ^ (j + 1)) ≤ 200 * grid (j + 1) i

/-- It suffices to check 3^j entries at step j, instead of all 3^(j+1) residues. -/
theorem sparse_grid_step_of_typeTwo (table : ℕ → ℕ → ℕ) (scale j : ℕ)
    (ht : ∀ a < 3 ^ j, GridStepAt (sparseGrid table scale) j (2 + 3 * a))
    {i : ℕ} (hi : i < 3 ^ (j + 1)) :
    GridStepAt (sparseGrid table scale) j i := by
  have hdvd : 3 ∣ (3 : ℕ) ^ (j + 1) := ⟨3 ^ j, by rw [pow_succ, mul_comm]⟩
  let i' := (2 * i) % (3 ^ (j + 1))
  have hd : i' % 3 = (2 * i) % 3 := Nat.mod_mod_of_dvd (2 * i) hdvd
  by_cases h₂ : i % 3 = 2
  · have hh : i / 3 < 3 ^ j := by rw [pow_succ] at hi; omega
    have hi' : 2 + 3 * (i / 3) = i := by omega
    simpa only [hi'] using ht (i / 3) hh
  · unfold GridStepAt
    rw [if_neg h₂, zero_add]
    by_cases h₁ : i % 3 = 1
    · have h'₂ : i' % 3 = 2 := by omega
      change 103 * sparseGrid table scale (j + 1) i' ≤ 200 * sparseGrid table scale (j + 1) i
      simp only [sparseGrid, if_pos h'₂, if_neg h₂, if_pos h₁]
      change 103 * table (j + 1) (i' / 3) ≤ 200 * ((103 * table (j + 1) (i' / 3) + 199) / 200)
      omega
    · have h'₀ : i' % 3 = 0 := by omega
      change 103 * sparseGrid table scale (j + 1) i' ≤ 200 * sparseGrid table scale (j + 1) i
      simp only [sparseGrid, h'₀, h₂, h₁, if_false, zero_ne_one,
        show (0 : ℕ) ≠ 2 by decide, Nat.mul_zero, le_refl]

#print axioms sparse_grid_step_of_typeTwo

end CollatzShadowing.LogFloor
