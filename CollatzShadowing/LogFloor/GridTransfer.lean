/-
Source: PROOF_EN.md §1, integer-grid initialization of (3).
The grid recurrence is a finite integer hypothesis.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GapCertificate

open scoped ENNReal

namespace CollatzShadowing.LogFloor

def gridResidue (k : ℕ) (y : ℤ) : ℕ := (y % ((3 : ℤ) ^ k)).toNat

private theorem gridResidue_nat (k i : ℕ) :
    gridResidue k (i : ℤ) = i % (3 ^ k) := by
  unfold gridResidue
  norm_cast

private theorem grid_invEdge_modEq {k : ℕ} {u v : ℤ}
    (h : u ≡ v [ZMOD (3 : ℤ) ^ (k + 1)]) :
    invEdge 1 u ≡ invEdge 1 v [ZMOD (3 : ℤ) ^ k] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  apply Int.modEq_iff_add_fac.mpr
  use 2 * t
  unfold invEdge
  rw [ht]
  have hv : (2 : ℤ) ^ 1 * (u + 3 ^ (k + 1) * t) - 1 =
      (2 : ℤ) ^ 1 * u - 1 + 3 * (3 ^ k * (2 * t)) := by rw [pow_succ]; ring
  rw [hv, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]

private theorem grid_invEdge_nat {i : ℕ} (hi : i % 3 = 2) :
    invEdge 1 (i : ℤ) = (((2 * i - 1) / 3 : ℕ) : ℤ) := by
  unfold invEdge
  have hn : 1 ≤ 2 * i := by omega
  push_cast [Nat.cast_sub hn]
  norm_num

private theorem grid_nat_inequality {a b c d : ℕ}
    (h : 200 * a + 103 * b ≤ 200 * c) :
    (103 / 200 : ℝ≥0∞) * ((b : ℝ≥0∞) / d) + (a : ℝ≥0∞) / d ≤ (c : ℝ≥0∞) / d := by
  have hn : (200 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (200 : ℝ≥0∞) ≠ ⊤ := by simp
  have hh : (200 : ℝ≥0∞) * a + (103 : ℝ≥0∞) * b ≤ (200 : ℝ≥0∞) * c := by
    exact_mod_cast h
  have hdiv (x : ℝ≥0∞) :
      200 * x / (200 * ↑d : ℝ≥0∞) = x / ↑d :=
    ENNReal.mul_div_mul_left _ _ hn ht
  calc
    _ = ((200 : ℝ≥0∞) * a + 103 * b) / (200 * ↑d) := by
      rw [ENNReal.add_div, hdiv]
      simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hn) (Or.inl ht)]
      ac_rfl
    _ ≤ (200 : ℝ≥0∞) * c / (200 * ↑d) := ENNReal.div_le_div_right hh _
    _ = _ := hdiv _

theorem critical_row_le_integer_grid (grid : ℕ → ℕ → ℕ) {d depth : ℕ}
    (hd : d ≠ 0) (base : d ≤ grid 0 0)
    (step : ∀ k < depth, ∀ i < 3 ^ (k + 1),
      (if i % 3 = 2 then 200 * grid k (((2 * i - 1) / 3) % 3 ^ k) else 0) +
        103 * grid (k + 1) ((2 * i) % 3 ^ (k + 1)) ≤ 200 * grid (k + 1) i) :
    ∀ k ≤ depth, ∀ y : ℤ,
      row ((103 : ℝ≥0∞) / 200) k y ≤ (grid k (gridResidue k y) : ℝ≥0∞) / d := by
  intro k
  induction k with
  | zero =>
      intro _ y
      change 1 ≤ (grid 0 (gridResidue 0 y) : ℝ≥0∞) / d
      have hh : (d : ℝ≥0∞) ≤ grid 0 0 := by exact_mod_cast base
      have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
      simpa [gridResidue, ENNReal.div_self hd' (by simp : (d : ℝ≥0∞) ≠ ⊤)] using
        ENNReal.div_le_div_right hh (d : ℝ≥0∞)
  | succ k ih =>
      intro hdepth
      have hz : (103 / 200 : ℝ≥0∞) < 1 := by
        have hcast : ENNReal.ofReal (103 / 200 : ℝ) = (103 / 200 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]
          simp
        rw [← hcast, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      apply row_le_of_recurrence_barrier hz k
      intro y
      let i := gridResidue (k + 1) y
      have hiZ : (i : ℤ) = y % ((3 : ℤ) ^ (k + 1)) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
      have hi : i < 3 ^ (k + 1) := by
        have hh : (i : ℤ) < (3 : ℤ) ^ (k + 1) := by
          rw [hiZ]
          exact Int.emod_lt_of_pos y (by positivity)
        exact_mod_cast hh
      have hym : (i : ℤ) ≡ y [ZMOD (3 : ℤ) ^ (k + 1)] := by
        rw [hiZ]
        exact Int.mod_modEq _ _
      have hclass : y % 3 = 2 ↔ i % 3 = 2 := by
        have h := (hym.of_dvd ⟨(3 : ℤ) ^ k, by rw [pow_succ, mul_comm]⟩).eq
        rw [← h]
        norm_cast
      have hdouble : gridResidue (k + 1) (2 * y) = (2 * i) % 3 ^ (k + 1) := by
        unfold gridResidue
        rw [← (hym.mul_left 2).eq]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using gridResidue_nat (k + 1) (2 * i)
      have hchild (hi' : i % 3 = 2) :
          gridResidue k (invEdge 1 y) = ((2 * i - 1) / 3) % 3 ^ k := by
        have h := (grid_invEdge_modEq hym).eq
        unfold gridResidue
        rw [← h, grid_invEdge_nat hi']
        exact gridResidue_nat k _
      have hh := step k (by omega) i hi
      have hold := ih (by omega) (invEdge 1 y)
      have hdle (A : ℕ) (hA : 200 * A + 103 * grid (k + 1) ((2 * i) % 3 ^ (k + 1)) ≤
          200 * grid (k + 1) i) :=
        grid_nat_inequality (d := d) hA
      change (103 / 200 : ℝ≥0∞) * (↑(grid (k + 1) (gridResidue (k + 1) (2 * y))) / d) +
        (if y % 3 = 2 then row ((103 : ℝ≥0∞) / 200) k (invEdge 1 y) else 0) ≤
          ↑(grid (k + 1) i) / d
      rw [hdouble]
      by_cases hy : y % 3 = 2
      · have hi' := hclass.mp hy
        rw [if_pos hi'] at hh
        rw [hchild hi'] at hold
        rw [if_pos hy]
        exact (add_le_add le_rfl hold).trans (hdle _ hh)
      · have hi' : i % 3 ≠ 2 := fun hh' => hy (hclass.mpr hh')
        rw [if_neg hi'] at hh
        simpa [hy] using hdle 0 (by simpa using hh)

/-- Periodicity reduces the initial reflected envelope to its least
representatives, provided the proposed envelope increases within each class. -/
theorem critical_initial_of_representatives (V : ℤ → ℝ≥0∞)
    (mono : ∀ r n : ℤ, 4 ≤ r → r ≤ n → r ≡ n [ZMOD 81] → V r ≤ V n)
    (initial : ∀ i : ℕ, i < 19683 →
      row ((103 : ℝ≥0∞) / 200) 10 (-(4 + 3 * (i : ℤ))) ≤ V (4 + 3 * (i : ℤ))) :
    ∀ n : ℤ, 4 ≤ n → n % 3 = 1 → row ((103 : ℝ≥0∞) / 200) 10 (-n) ≤ V n := by
  intro n hn hc
  let a := (n - 4) % (59049 : ℤ)
  let r := 4 + a
  have ha₀ : 0 ≤ a := Int.emod_nonneg _ (by decide)
  have ha₁ : a < 59049 := Int.emod_lt_of_pos _ (by decide)
  have hr₀ : 4 ≤ r := by dsimp [r]; omega
  have hr₁ : r ≤ n := by dsimp [r, a]; omega
  have hr : r ≡ n [ZMOD (3 : ℤ) ^ 10] := by
    change 4 + a ≡ n [ZMOD 59049]
    have hr' := (Int.mod_modEq (n - 4) 59049).add_left 4
    rwa [show 4 + (n - 4) = n by omega] at hr'
  have hr₈₁ : r ≡ n [ZMOD 81] := hr.of_dvd (by decide)
  have hr₃ : r % 3 = 1 := (hr.of_dvd (by decide : (3 : ℤ) ∣ 3 ^ 10)).eq.trans hc
  let i := (a / 3).toNat
  have hiZ : (i : ℤ) = a / 3 := Int.toNat_of_nonneg (by omega)
  have hir : r = 4 + 3 * (i : ℤ) := by
    dsimp [r] at hr₃ ⊢
    rw [hiZ]
    omega
  have hi : i < 19683 := by omega
  calc
    _ = row ((103 : ℝ≥0∞) / 200) 10 (-r) := row_periodic _ _ hr.neg.symm
    _ ≤ V r := by simpa only [hir] using initial i hi
    _ ≤ V n := mono r n hr₀ hr₁ hr₈₁

#print axioms critical_row_le_integer_grid
#print axioms critical_initial_of_representatives

end CollatzShadowing.LogFloor
