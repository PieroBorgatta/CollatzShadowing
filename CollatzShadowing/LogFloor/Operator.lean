/-
Source: PROOF_EN.md, statement and §4, the inverse operator on odd units.
Proves order bounds for the operator and its correspondence with actual Syracuse edges.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.CollatzBridge
import CollatzShadowing.LogFloor.Rows

open scoped ENNReal

namespace CollatzShadowing.LogFloor

def IsUnitOdd (x : ℕ) : Prop := x % 2 = 1 ∧ x % 3 ≠ 0

instance (x : ℕ) : Decidable (IsUnitOdd x) :=
  inferInstanceAs (Decidable (x % 2 = 1 ∧ x % 3 ≠ 0))

def parent (e y : ℕ) : ℕ := (2 ^ e * y - 1) / 3

def Admissible (e y : ℕ) : Prop :=
  (2 ^ e * y) % 3 = 1 ∧ IsUnitOdd (parent e y)

instance (e y : ℕ) : Decidable (Admissible e y) :=
  inferInstanceAs (Decidable ((2 ^ e * y) % 3 = 1 ∧ IsUnitOdd (parent e y)))

noncomputable def KTerm (h : ℕ → ℝ≥0∞) (e y : ℕ) : ℝ≥0∞ :=
  if Admissible (e + 1) y then (3 : ℝ≥0∞) / 2 ^ (e + 1) * h (parent (e + 1) y) else 0

noncomputable def K (h : ℕ → ℝ≥0∞) (y : ℕ) : ℝ≥0∞ := ∑' e : ℕ, KTerm h e y

theorem K_mono {h h' : ℕ → ℝ≥0∞} (hh : h ≤ h') : K h ≤ K h' := by
  intro y
  apply ENNReal.tsum_le_tsum
  intro e
  unfold KTerm
  split_ifs
  · exact mul_le_mul_left' (hh _) _
  · exact le_rfl

theorem K_term_le (h : ℕ → ℝ≥0∞) (e y : ℕ) : KTerm h e y ≤ K h y :=
  ENNReal.le_tsum e

theorem K_two_terms_le (h : ℕ → ℝ≥0∞) {e f : ℕ} (hne : e ≠ f) (y : ℕ) :
    KTerm h e y + KTerm h f y ≤ K h y := by
  simpa [hne] using (ENNReal.sum_le_tsum (f := fun a => KTerm h a y) {e, f})

/-- The arithmetic connector used in the paper's finite chain. -/
theorem actual_connector {e x y : ℕ} (he : 0 < e) (hy : Odd y)
    (edge : 3 * x + 1 = 2 ^ e * y) :
    Odd x ∧ 0 < x ∧ syracuseExponent x = e ∧ S x = y := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have twice : 3 * x + 1 = 2 * (2 ^ b * y) := by rw [edge, pow_succ]; ring
  have hodd : Odd x := ⟨x / 2, by omega⟩
  exact ⟨hodd, by omega, syracuseStep_of_num_eq_two_pow_mul_odd edge hy⟩

theorem parent_eq_of_syracuse {x y e : ℕ} (_hx : Odd x)
    (he : syracuseExponent x = e) (hy : S x = y) : x = parent e y := by
  have hstep : syracuseStepWithExponent e x = y := by
    simpa [syracuseStepWithExponent, S, syracuseNumerator, he] using hy
  have ha := pow_mul_syracuseStepWithExponent_eq_of_exponent he
  rw [hstep] at ha
  unfold parent
  omega

#print axioms K_mono
#print axioms K_term_le
#print axioms K_two_terms_le
#print axioms actual_connector
#print axioms parent_eq_of_syracuse

end CollatzShadowing.LogFloor
