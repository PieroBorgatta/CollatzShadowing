/-
Source: PROOF_EN.md §4, the existence of the two portal exponents.
Proves by binomial lifting that powers of two act transitively on the
unit residues modulo powers of three. Both exponents can exceed one.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CollatzShadowing.LogFloor

private theorem four_power_lift (j : ℕ) :
    ∃ c : ℤ, (4 : ℤ) ^ ((3 : ℕ) ^ j) = 1 + (3 : ℤ) ^ (j + 1) * c ∧
      c ≡ 1 [ZMOD 3] := by
  induction j with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ j ih =>
      obtain ⟨c, hc, hmod⟩ := ih
      let q := (3 : ℤ) ^ j
      refine ⟨c + 3 * (q * c ^ 2 + q ^ 2 * c ^ 3), ?_, ?_⟩
      · change (4 : ℤ) ^ ((3 : ℕ) ^ (j + 1)) = _
        rw [pow_succ (3 : ℕ) j, pow_mul, hc, pow_succ (3 : ℤ) (j + 1), pow_succ (3 : ℤ) j]
        dsimp [q]
        ring
      · have hz : 3 * (q * c ^ 2 + q ^ 2 * c ^ 3) ≡ 0 [ZMOD 3] :=
          (dvd_mul_right 3 _).modEq_zero_int
        simpa using hmod.add hz

private theorem choose_lift_digit (a c q : ℤ) (ha : a % 3 ≠ 0)
    (hc : c ≡ 1 [ZMOD 3]) :
    ∃ t : ℕ, (3 : ℤ) ∣ q + (t : ℤ) * c * a := by
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have he (v : ℤ) : ((v % 3).toNat : ℤ) = v % 3 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  rcases ha' with ha₁ | ha₂
  · let t := ((-q) % 3).toNat
    refine ⟨t, Int.modEq_zero_iff_dvd.mp ?_⟩
    have ht : (t : ℤ) ≡ -q [ZMOD 3] := by rw [he]; exact Int.mod_modEq _ _
    have h : q + (t : ℤ) * c * a ≡ q + (-q) * 1 * 1 [ZMOD 3] :=
      ((ht.mul hc).mul (show a ≡ 1 [ZMOD 3] from ha₁)).add_left _
    simpa using h
  · let t := (q % 3).toNat
    refine ⟨t, Int.modEq_zero_iff_dvd.mp ?_⟩
    have ht : (t : ℤ) ≡ q [ZMOD 3] := by rw [he]; exact Int.mod_modEq _ _
    have h : q + (t : ℤ) * c * a ≡ q + q * 1 * 2 [ZMOD 3] :=
      ((ht.mul hc).mul (show a ≡ 2 [ZMOD 3] from ha₂)).add_left _
    exact h.trans ((show (3 : ℤ) ∣ q + q * 1 * 2 from ⟨q, by ring⟩).modEq_zero_int)

/-- The residue of a unit can be changed to any other unit by a power of two. -/
theorem exists_power_two_unit_congr {a b : ℤ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) (j : ℕ) :
    ∃ e : ℕ, 1 < e ∧ (2 : ℤ) ^ e * a ≡ b [ZMOD (3 : ℤ) ^ (j + 1)] := by
  induction j with
  | zero =>
      by_cases h : a % 3 = b % 3
      · exact ⟨2, by decide, by norm_num [Int.ModEq]; omega⟩
      · exact ⟨3, by decide, by norm_num [Int.ModEq]; omega⟩
  | succ j ih =>
      obtain ⟨e, he, hab⟩ := ih
      obtain ⟨c, hc, hcmod⟩ := four_power_lift j
      let D := (3 : ℤ) ^ (j + 1)
      let A := (2 : ℤ) ^ e * a
      have hab' : A ≡ b [ZMOD D] := hab
      obtain ⟨q, hq⟩ := hab'.symm.dvd
      have hAmod : A % 3 ≠ 0 := by
        have h₃ : A ≡ b [ZMOD 3] :=
          hab'.of_dvd (dvd_pow_self _ (by omega))
        rw [h₃.eq]
        exact hb
      obtain ⟨t, r, hr⟩ := choose_lift_digit A c q hAmod hcmod
      have hfactor (s : ℕ) : (1 + D * c) ^ s ≡ 1 + D * (s : ℤ) * c [ZMOD 3 * D] := by
        induction s with
        | zero => simp
        | succ s ihs =>
            rw [pow_succ]
            apply (ihs.mul_right (1 + D * c)).trans
            apply Int.modEq_iff_dvd.mpr
            refine ⟨-((3 : ℤ) ^ j) * (s : ℤ) * c ^ 2, ?_⟩
            push_cast
            dsimp [D]
            rw [pow_succ (3 : ℤ) j]
            ring
      have hgood : A * (1 + D * (t : ℤ) * c) ≡ b [ZMOD 3 * D] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨-r, by linear_combination -hq - D * hr⟩
      refine ⟨e + (2 * 3 ^ j) * t, by omega, ?_⟩
      have hh := ((hfactor t).mul_left A).trans hgood
      have hd : 3 * D = (3 : ℤ) ^ (j + 1 + 1) :=
        (pow_succ' (3 : ℤ) (j + 1)).symm
      rw [hd] at hh
      rw [pow_add (2 : ℤ) e ((2 * 3 ^ j) * t), pow_mul (2 : ℤ) (2 * 3 ^ j) t,
        pow_mul (2 : ℤ) 2 (3 ^ j)]
      change (2 : ℤ) ^ e * ((4 : ℤ) ^ ((3 : ℕ) ^ j)) ^ t * a ≡ b [ZMOD (3 : ℤ) ^ (j + 1 + 1)]
      rw [hc, mul_right_comm]
      exact hh

theorem exists_portal_exponents {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (ha : a % 3 ≠ 0) :
    ∃ e f : ℕ, 1 < e ∧ 1 < f ∧
      ((2 : ℤ) ^ e * a ≡ -2 [ZMOD (3 : ℤ) ^ ell]) ∧
      ((2 : ℤ) ^ f ≡ -(3 * b + 1) [ZMOD (3 : ℤ) ^ (k + 1)]) := by
  obtain ⟨e, he, hₑ⟩ := exists_power_two_unit_congr ha (by decide : (-2 : ℤ) % 3 ≠ 0) (ell - 1)
  obtain ⟨f, hf, h_f⟩ := exists_power_two_unit_congr
    (by decide : (1 : ℤ) % 3 ≠ 0) (by omega : (-(3 * b + 1)) % 3 ≠ 0) k
  rw [show ell - 1 + 1 = ell by omega] at hₑ
  exact ⟨e, f, he, hf, hₑ, by simpa only [mul_one] using h_f⟩

#print axioms exists_power_two_unit_congr
#print axioms exists_portal_exponents

end CollatzShadowing.LogFloor
