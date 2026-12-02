/-
Source: PROOF_EN.md §4, the fixed-exponent inverse chain and inequality (9).
The two exponent congruences are explicit hypotheses. This module gives the
finite obstruction, including the lower and upper height bounds for the target.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Operator
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Positivity

open scoped ENNReal

namespace CollatzShadowing.LogFloor

private theorem residue_three {m : ℕ} (hm : 1 ≤ m) {a b : ℤ}
    (h : a ≡ b [ZMOD (3 : ℤ) ^ m]) : a ≡ b [ZMOD 3] :=
  h.of_dvd (dvd_pow_self _ (by omega))

private theorem exists_odd_portal (e m : ℕ) (hm : 1 ≤ m) :
    ∃ y : ℕ, IsUnitOdd y ∧ y < 2 * 3 ^ m ∧
      (2 : ℤ) ^ e * (y : ℤ) ≡ -2 [ZMOD (3 : ℤ) ^ m] := by
  let M : ℤ := 3 ^ m
  have hM : 0 < M := by dsimp [M]; positivity
  have hcop := (by decide : Nat.Coprime 2 3).pow e m
  have hbezout := Nat.gcd_eq_gcd_ab (2 ^ e) (3 ^ m)
  rw [hcop.gcd_eq_one] at hbezout
  push_cast at hbezout
  let t : ℤ := -2 * Nat.gcdA (2 ^ e) (3 ^ m)
  have ht : (2 : ℤ) ^ e * t ≡ -2 [ZMOD M] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2 * Nat.gcdB (2 ^ e) (3 ^ m), ?_⟩
    dsimp [t, M]
    linear_combination -2 * hbezout
  let u := t % M
  have hu₀ : 0 ≤ u := Int.emod_nonneg _ hM.ne'
  have huM : u < M := Int.emod_lt_of_pos _ hM
  have hmodd : M % 2 = 1 := by
    have h : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
    simpa [M] using (h.pow m).eq
  let v := if u % 2 = 1 then u else u + M
  have hvmod : v ≡ t [ZMOD M] := by
    have hu := Int.mod_modEq t M
    dsimp [v, u]
    split_ifs
    · exact hu
    · exact (Int.modEq_iff_add_fac.mpr ⟨-1, by ring⟩ :
        t % M + M ≡ t % M [ZMOD M]).trans hu
  have hvodd : v % 2 = 1 := by dsimp [v]; split_ifs <;> omega
  have hv₀ : 0 ≤ v := by dsimp [v]; split_ifs <;> omega
  have hvbound : v < 2 * M := by dsimp [v]; split_ifs <;> omega
  have hh := (hvmod.mul_left ((2 : ℤ) ^ e)).trans ht
  have hun : v % 3 ≠ 0 := by
    intro hz
    have hzero : (2 : ℤ) ^ e * v ≡ 0 [ZMOD 3] :=
      (Int.dvd_of_emod_eq_zero hz).modEq_zero_int.mul_left _
    have := (hzero.symm.trans (residue_three hm hh)).eq
    norm_num at this
  refine ⟨v.toNat, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show ((v.toNat : ℤ) % 2) = 1 by simpa [Int.toNat_of_nonneg hv₀] using hvodd)
  · exact_mod_cast (show ((v.toNat : ℤ) % 3) ≠ 0 by simpa [Int.toNat_of_nonneg hv₀] using hun)
  · exact_mod_cast (show (v.toNat : ℤ) < 2 * 3 ^ m by
      simpa [M, Int.toNat_of_nonneg hv₀] using hvbound)
  · simpa [Int.toNat_of_nonneg hv₀] using hh

private theorem parent_affine_from_residue {e y : ℕ}
    (h : (2 : ℤ) ^ e * (y : ℤ) ≡ 1 [ZMOD 3]) :
    3 * parent e y + 1 = 2 ^ e * y := by
  have hm : (2 ^ e * y) % 3 = 1 := by
    exact_mod_cast (show ((2 : ℤ) ^ e * (y : ℤ)) % 3 = 1 from h.eq)
  unfold parent
  omega

private theorem parent_residue {e y m : ℕ} {a : ℤ} (hm : 1 ≤ m + 1)
    (h : (2 : ℤ) ^ e * (y : ℤ) ≡ 3 * a + 1 [ZMOD (3 : ℤ) ^ (m + 1)]) :
    ↑(parent e y) ≡ a [ZMOD (3 : ℤ) ^ m] := by
  have h₃ : (2 : ℤ) ^ e * (y : ℤ) ≡ 1 [ZMOD 3] :=
    (residue_three hm h).trans (show (3 * a + 1) % 3 = (1 : ℤ) % 3 by omega)
  have ha := parent_affine_from_residue h₃
  have ha' : 3 * (parent e y : ℤ) + 1 = 2 ^ e * (y : ℤ) := by exact_mod_cast ha
  rw [← ha', pow_succ, mul_comm ((3 : ℤ) ^ m) 3] at h
  exact (h.add_right_cancel' 1).mul_left_cancel' (by decide : (3 : ℤ) ≠ 0)

private theorem parent_of_residue_unit {e y m : ℕ} {a : ℤ} (he : 0 < e)
    (hy : IsUnitOdd y) (hm : 1 ≤ m) (ha : a % 3 ≠ 0)
    (h : (2 : ℤ) ^ e * (y : ℤ) ≡ 3 * a + 1 [ZMOD (3 : ℤ) ^ (m + 1)]) :
    IsUnitOdd (parent e y) ∧ ↑(parent e y) ≡ a [ZMOD (3 : ℤ) ^ m] ∧ Admissible e y := by
  have h₃ := (residue_three (by omega) h).trans
    (show (3 * a + 1) % 3 = (1 : ℤ) % 3 by omega)
  have hid := parent_affine_from_residue h₃
  have hres := parent_residue (by omega) h
  have ⟨hodd, _, _, _⟩ := actual_connector he (show Odd y from ⟨y / 2, by have := hy.1; omega⟩) hid
  have hunit : IsUnitOdd (parent e y) := by
    constructor
    · obtain ⟨r, hr⟩ := hodd
      omega
    · have hp : (parent e y : ℤ) % 3 ≠ 0 := by rw [(residue_three hm hres).eq]; exact ha
      exact_mod_cast hp
  exact ⟨hunit, hres, by
    refine ⟨?_, hunit⟩
    exact_mod_cast (show ((2 : ℤ) ^ e * (y : ℤ)) % 3 = 1 from h₃.eq)⟩

private theorem normalized_coefficients (e : ℕ) :
    (2 / 3 : ℝ≥0∞) * (3 / 2 ^ e) = 2 / 2 ^ e := by
  simp only [div_eq_mul_inv]
  calc
    (2 : ℝ≥0∞) * 3⁻¹ * (3 * (2 ^ e)⁻¹) =
        2 * (3⁻¹ * 3) * (2 ^ e)⁻¹ := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

private theorem normalized_step (h : ℕ → ℝ≥0∞) {y f : ℕ} (hf : 0 < f) (hf₁ : f ≠ 1)
    (hy₁ : Admissible 1 y) (hyf : Admissible f y)
    (hs : K h y ≤ (3 / 2 : ℝ≥0∞) * h y) :
    h (parent 1 y) + (2 / 2 ^ f : ℝ≥0∞) * h (parent f y) ≤ h y := by
  have hd : 0 ≠ f - 1 := by omega
  have ht := (K_two_terms_le h hd y).trans hs
  have hf' : f - 1 + 1 = f := by omega
  simp only [KTerm, zero_add, hf', if_pos hy₁, if_pos hyf] at ht
  have hmul := mul_le_mul_right ht (2 / 3 : ℝ≥0∞)
  have h₁ := normalized_coefficients 1
  rw [pow_one, ENNReal.div_self (by norm_num) (by simp)] at h₁
  simpa only [mul_add, ← mul_assoc, normalized_coefficients, pow_one, h₁, one_mul] using hmul

private theorem portal_step (h : ℕ → ℝ≥0∞) {y e : ℕ} (he : 0 < e)
    (hy : Admissible e y) (hs : K h y ≤ (3 / 2 : ℝ≥0∞) * h y) :
    2 * h (parent e y) ≤ (2 : ℝ≥0∞) ^ e * h y := by
  have he' : e - 1 + 1 = e := by omega
  have ht := (K_term_le h (e - 1) y).trans hs
  simp only [KTerm, he', if_pos hy] at ht
  have hmul := mul_le_mul_right ht (2 / 3 : ℝ≥0∞)
  have h₁ := normalized_coefficients 1
  rw [pow_one, ENNReal.div_self (by norm_num) (by simp)] at h₁
  have hn : (2 : ℝ≥0∞) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht' : (2 : ℝ≥0∞) ^ e ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hnorm : (2 / 2 ^ e : ℝ≥0∞) * h (parent e y) ≤ h y := by
    simpa only [← mul_assoc, normalized_coefficients, pow_one, h₁, one_mul] using hmul
  rw [← ENNReal.mul_div_right_comm, ENNReal.div_le_iff_le_mul (Or.inl hn) (Or.inl ht'),
    mul_comm (h y)] at hnorm
  exact hnorm

private theorem chain_side_sum (backbone side : ℕ → ℝ≥0∞) (n : ℕ)
    (step : ∀ i < n, backbone (i + 1) + side i ≤ backbone i) :
    backbone n + ∑ i ∈ Finset.range n, side i ≤ backbone 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = (backbone (n + 1) + side n) + ∑ i ∈ Finset.range n, side i := by
          rw [add_comm (∑ i ∈ Finset.range n, side i) (side n), add_assoc]
        _ ≤ backbone n + ∑ i ∈ Finset.range n, side i := add_le_add (step n (by omega)) le_rfl
        _ ≤ _ := ih fun i hi => step i (by omega)

private theorem parent_le (e y : ℕ) : parent e y ≤ 2 ^ e * y := by
  unfold parent
  omega

private theorem one_parent_le (y : ℕ) : parent 1 y ≤ y := by
  unfold parent
  rw [pow_one]
  omega

/-- Finite two-ball obstruction, conditional on the two prescribed exponent congruences. -/
theorem finite_two_ball {a b : ℤ} {ell k n e f : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (hn : 1 ≤ n) (he : 1 ≤ e) (hf : 1 ≤ f) (hf₁ : f ≠ 1)
    (hb : b % 3 ≠ 0)
    (hea : (2 : ℤ) ^ e * a ≡ -2 [ZMOD (3 : ℤ) ^ ell])
    (hfb : (2 : ℤ) ^ f ≡ -(3 * b + 1) [ZMOD (3 : ℤ) ^ (k + 1)])
    (h : ℕ → ℝ≥0∞) (hs : ∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y) :
    ∃ y : ℕ, ∃ side : ℕ → ℕ,
      IsUnitOdd y ∧ (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] ∧
      y < 2 * 3 ^ max ell (k + n + 1) ∧
      3 ^ max ell (k + n + 1) ≤ 2 ^ e * y + 2 ∧
      (∀ i < n, IsUnitOdd (side i) ∧ (side i : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] ∧
        side i ≤ 2 ^ (e + f) * y) ∧
      4 * (∑ i ∈ Finset.range n, h (side i)) ≤ (2 : ℝ≥0∞) ^ (e + f) * h y := by
  let R := max ell (k + n + 1)
  have hR : 1 ≤ R := le_trans hell (le_max_left ..)
  obtain ⟨y, hy, hybound, hyp⟩ := exists_odd_portal e R hR
  have hyell := hyp.of_dvd (pow_dvd_pow _ (le_max_left ell (k + n + 1)))
  have hecop : IsCoprime ((2 : ℤ) ^ e) ((3 : ℤ) ^ ell) := by
    have hh := Nat.gcd_eq_gcd_ab (2 ^ e) (3 ^ ell)
    rw [((by decide : Nat.Coprime 2 3).pow e ell).gcd_eq_one] at hh
    push_cast at hh
    refine ⟨Nat.gcdA (2 ^ e) (3 ^ ell), Nat.gcdB (2 ^ e) (3 ^ ell), ?_⟩
    rw [mul_comm _ ((2 : ℤ) ^ e), mul_comm _ ((3 : ℤ) ^ ell)]
    exact hh.symm
  have hya : (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] := by
    apply Int.modEq_iff_dvd.mpr
    apply hecop.symm.dvd_of_dvd_mul_left
    simpa only [← mul_sub] using (hyell.trans hea.symm).dvd
  have hylower : 3 ^ R ≤ 2 ^ e * y + 2 := by
    have hdiv : (3 : ℤ) ^ R ∣ (2 : ℤ) ^ e * (y : ℤ) + 2 := by
      apply Int.dvd_neg.mp
      rw [show -((2 : ℤ) ^ e * (y : ℤ) + 2) = -2 - 2 ^ e * (y : ℤ) by ring]
      exact hyp.dvd
    have hnat : 3 ^ R ∣ 2 ^ e * y + 2 := by exact_mod_cast hdiv
    exact Nat.le_of_dvd (by omega) hnat
  have hyp' : (2 : ℤ) ^ e * (y : ℤ) ≡ 3 * (-1) + 1 [ZMOD (3 : ℤ) ^ (k + n + 1)] :=
    hyp.of_dvd (pow_dvd_pow _ (le_max_right ell (k + n + 1)))
  obtain ⟨hy₀, hres₀, hadm₀⟩ := parent_of_residue_unit he hy (by omega) (by decide) hyp'
  let backbone : ℕ → ℕ := fun i => (parent 1)^[i] (parent e y)
  let side := fun i => parent f (backbone i)
  have hback0 : backbone 0 = parent e y := rfl
  have hbackSucc (i : ℕ) : backbone (i + 1) = parent 1 (backbone i) := by
    simp [backbone, Function.iterate_succ_apply']
  have hb₀ : ∀ i ≤ n, IsUnitOdd (backbone i) ∧
      ↑(backbone i) ≡ -1 [ZMOD (3 : ℤ) ^ (k + n - i)] := by
    intro i hi
    induction i with
    | zero => simpa [hback0] using And.intro hy₀ hres₀
    | succ i ih =>
        obtain ⟨hu, hr⟩ := ih (by omega)
        have hprod := hr.mul_left 2
        rw [show k + n - i = k + n - (i + 1) + 1 by omega] at hprod
        obtain ⟨hu', hr', _⟩ := parent_of_residue_unit (e := 1) (by decide) hu
          (by omega : 1 ≤ k + n - (i + 1)) (by decide : (-1 : ℤ) % 3 ≠ 0) hprod
        simpa [hbackSucc] using And.intro hu' hr'
  have hadm (i : ℕ) (hi : i < n) :
      Admissible 1 (backbone i) ∧ Admissible f (backbone i) ∧
      IsUnitOdd (side i) ∧ (side i : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] := by
    obtain ⟨hu, hr⟩ := hb₀ i (by omega)
    have hr' := hr.of_dvd (pow_dvd_pow _ (show k + 1 ≤ k + n - i by omega))
    have hport : (2 : ℤ) ^ f * (backbone i : ℤ) ≡ 3 * b + 1 [ZMOD (3 : ℤ) ^ (k + 1)] := by
      convert (hr'.mul_left ((2 : ℤ) ^ f)).trans (by simpa using hfb.neg) using 1
    obtain ⟨hu', hr'', hfadm⟩ := parent_of_residue_unit hf hu hk hb hport
    obtain ⟨_, _, h₁⟩ := parent_of_residue_unit (e := 1) (by decide) hu hk
      (by decide : (-1 : ℤ) % 3 ≠ 0) (hr'.mul_left 2)
    exact ⟨h₁, hfadm, hu', hr''⟩
  refine ⟨y, side, hy, hya, hybound, hylower, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _, hu, hr⟩ := hadm i hi
    refine ⟨hu, hr, ?_⟩
    have hbound (j : ℕ) : backbone j ≤ parent e y := by
      induction j with
      | zero => simp [hback0]
      | succ j ih => rw [hbackSucc]; exact (one_parent_le _).trans ih
    calc
      side i ≤ 2 ^ f * backbone i := parent_le _ _
      _ ≤ 2 ^ f * (2 ^ e * y) := Nat.mul_le_mul_left _ ((hbound i).trans (parent_le _ _))
      _ = 2 ^ (e + f) * y := by rw [pow_add]; ac_rfl
  · have htel := chain_side_sum (fun i => h (backbone i))
      (fun i => (2 / 2 ^ f : ℝ≥0∞) * h (side i)) n (by
        intro i hi
        dsimp only
        rw [hbackSucc]
        exact normalized_step h hf hf₁ (hadm i hi).1 (hadm i hi).2.1 (hs _ (hb₀ i (by omega)).1))
    have hp := portal_step h he hadm₀ (hs y hy)
    have htel' : (2 / 2 ^ f : ℝ≥0∞) * (∑ i ∈ Finset.range n, h (side i)) ≤ h (parent e y) := by
      rw [Finset.mul_sum]
      exact le_trans le_add_self (htel.trans_eq (congrArg h hback0))
    have htwo : (2 : ℝ≥0∞) ^ f ≠ 0 := pow_ne_zero _ (by norm_num)
    have htop : (2 : ℝ≥0∞) ^ f ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    have hscale : (2 * 2 ^ f : ℝ≥0∞) * (2 / 2 ^ f) = 4 := by
      simp only [div_eq_mul_inv]
      calc
        (2 * 2 ^ f : ℝ≥0∞) * (2 * (2 ^ f)⁻¹) = (2 * 2) * (2 ^ f * (2 ^ f)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel htwo htop, mul_one]; norm_num
    calc
      _ = (2 * 2 ^ f : ℝ≥0∞) * ((2 / 2 ^ f) * (∑ i ∈ Finset.range n, h (side i))) := by
        rw [← mul_assoc, hscale]
      _ ≤ (2 * 2 ^ f : ℝ≥0∞) * h (parent e y) := mul_le_mul_right htel' _
      _ = (2 : ℝ≥0∞) ^ f * (2 * h (parent e y)) := by ac_rfl
      _ ≤ (2 : ℝ≥0∞) ^ f * ((2 : ℝ≥0∞) ^ e * h y) := mul_le_mul_right hp _
      _ = _ := by rw [pow_add]; ac_rfl

#print axioms finite_two_ball

end CollatzShadowing.LogFloor
