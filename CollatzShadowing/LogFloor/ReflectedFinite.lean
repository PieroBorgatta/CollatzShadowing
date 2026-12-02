/-
Source: PROOF_EN.md §1, integer certificates for the reflected operator.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.ReflectedRepresentatives
import Mathlib.Algebra.BigOperators.Field

open scoped ENNReal

namespace CollatzShadowing.LogFloor

namespace ReflectedCertificate

def denominator : ℕ := 10 ^ 10
def representative (i : ℕ) : ℕ := 4 + 3 * i
def coeff (n : ℕ) : ℕ := reflectedCoefficients.getD ((n % 81) / 3) 0
def child (n j : ℕ) : ℕ := (2 ^ (2 * j + 1) * n + 1) / 3
def rounded (i j : ℕ) : ℕ := (reflectedRootRows.getD i []).getD j 0

def inflated (n j : ℕ) : ℕ :=
  if child n j % 3 = 2 then 2 * child n j else child n j

def tick (n j : ℕ) : ℕ := if child n j % 3 = 2 then 2 * j + 1 else 2 * j

def validRoot (i j : ℕ) : Bool :=
  let n := representative i
  if child n j % 3 = 0 then rounded i j == 0
  else decide ((inflated n j - 1) * denominator ^ 4 ≤ rounded i j ^ 4 * (n - 1))

def summand (i j : ℕ) : ℕ :=
  let n := representative i
  let t := tick n j
  103 ^ t * 200 ^ (80 - t) * coeff (inflated n j) * rounded i j

def truncNum (i : ℕ) : ℕ := ∑ j ∈ Finset.range 40, summand i j
def truncDen (i : ℕ) : ℕ := 200 ^ 80 * coeff (representative i) * denominator
def tailNum : ℕ := 309 ^ 81 * 200 * 500 * 1466124
def tailDen : ℕ := 500 ^ 81 * 103 * (500 - 309) * 192598
def upperNum (i : ℕ) : ℕ := truncNum i * tailDen + tailNum * truncDen i
def upperDen (i : ℕ) : ℕ := truncDen i * tailDen

private def validRow (i : ℕ) : Bool :=
  (List.range 40).all (validRoot i) && decide (20 * upperNum i < 19 * upperDen i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_checked : (List.range 81).all validRow = true := by decide +kernel

private theorem four_checked :
    3 * denominator ^ 4 ≤ reflectedRootThree ^ 4 ∧
      40 * coeff 4 * reflectedRootThree * upperNum 0 <
        10 ^ 7 * denominator * upperDen 0 := by
  decide +kernel

private theorem coeff_nat (n : ℕ) : coeff n = criticalPotentialCoeff (n : ℤ) := by
  unfold coeff criticalPotentialCoeff
  have hh : ((n : ℤ) % 81).toNat = n % 81 := by norm_cast
  rw [hh]

private theorem child_nat (n j : ℕ) :
    (child n j : ℤ) = reflectedChild j (n : ℤ) := by
  unfold child reflectedChild
  push_cast
  norm_num

private theorem representative_domain (i : ℕ) : InReflectedDomain (representative i : ℤ) := by
  unfold representative InReflectedDomain
  push_cast
  omega

private theorem fourth_root_bound {m n h d : ℕ} (hm : 1 ≤ m) (hn : 1 < n) (hd : 0 < d)
    (hcheck : (m - 1) * d ^ 4 ≤ h ^ 4 * (n - 1)) :
    (((m : ℝ) - 1) / ((n : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ (h : ℝ) / d := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcast : ((m : ℝ) - 1) * (d : ℝ) ^ 4 ≤ (h : ℝ) ^ 4 * ((n : ℝ) - 1) := by
    have hc : ((m - 1 : ℕ) : ℝ) * (d : ℝ) ^ 4 ≤ (h : ℝ) ^ 4 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcheck
    simpa only [Nat.cast_sub hm, Nat.cast_sub hn.le, Nat.cast_one] using hc
  have hnn : 0 ≤ ((m : ℝ) - 1) / ((n : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num
  rw [div_pow]
  exact (div_le_div_iff₀ (by linarith) (pow_pos hdR _)).mpr hcast

private theorem common_denominator (base num child parent root d : ℝ) {tick : ℕ}
    (ht : tick ≤ 80) (hb : base ≠ 0) (hp : parent ≠ 0) (hd : d ≠ 0) :
    (num / base) ^ tick * (child / parent) * (root / d) =
      (num ^ tick * base ^ (80 - tick) * child * root) / (base ^ (80 : ℕ) * parent * d) := by
  have hpow : base ^ (80 : ℕ) = base ^ (80 - tick) * base ^ tick := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  rw [div_pow, hpow]
  field_simp

private theorem critical_piece_le {i j : ℕ} (hi : i < 81) (hj : j < 40) :
    criticalNormalizedTerm (representative i : ℤ) j ≤
      (summand i j : ℝ) / truncDen i := by
  let n := representative i
  let q := child n j
  have hn : InReflectedDomain (n : ℤ) := representative_domain i
  have hn₁ : 1 < n := by dsimp [n, representative]; omega
  have hqZ : reflectedChild j (n : ℤ) = q := (child_nat n j).symm
  have hq : 1 ≤ q := by
    have hh := (reflected_child_height hn j 1 (by decide) (by decide)).1
    rw [hqZ, one_mul] at hh
    push_cast at hh
    exact_mod_cast (show (1 : ℝ) ≤ q by linarith only [hh])
  have hclass : ((q : ℤ) % 3) = (q % 3 : ℕ) := by norm_cast
  have hrw : validRoot i j = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp rows_checked i (List.mem_range.mpr hi))).1
      j (List.mem_range.mpr hj)
  have hc : (0 : ℝ) < (coeff n : ℝ) := by
    rw [coeff_nat]
    exact_mod_cast (by
      have hh := (criticalPotentialCoeff_bounds (n : ℤ)).1
      omega : 0 < criticalPotentialCoeff (n : ℤ))
  have hd : (0 : ℝ) < denominator := by norm_num [denominator]
  have hactive (u : ℕ) (hu : 1 ≤ u)
      (hm : inflated n j = u * q) (ht : tick n j ≤ 80)
      (hcheck : (u * q - 1) * denominator ^ 4 ≤ rounded i j ^ 4 * (n - 1)) :
      criticalNormalizedPiece (n : ℤ) j (u : ℤ) (tick n j) ≤
        (summand i j : ℝ) / truncDen i := by
    have hht : 1 ≤ u * q := one_le_mul_of_one_le_of_one_le hu hq
    have hroot := fourth_root_bound hht hn₁ (by decide : 0 < denominator) hcheck
    unfold criticalNormalizedPiece reflectedHeightRatio
    rw [hqZ, ← Int.natCast_mul, ← coeff_nat, ← coeff_nat]
    push_cast
    calc
      _ ≤ (103 / 200 : ℝ) ^ tick n j *
            ((coeff (u * q) : ℝ) / coeff n) * ((rounded i j : ℝ) / denominator) :=
        mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul] using hroot) (by positivity)
      _ = (summand i j : ℝ) / truncDen i := by
        unfold summand truncDen
        change _ = ((103 ^ tick n j * 200 ^ (80 - tick n j) * coeff (inflated n j) *
          rounded i j : ℕ) : ℝ) / ((200 ^ 80 * coeff n * denominator : ℕ) : ℝ)
        rw [hm]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact common_denominator 200 103 _ _ _ _ ht (by norm_num) hc.ne' hd.ne'
  have hclass₁ : ((q : ℤ) % 3 = 1) ↔ q % 3 = 1 := by
    rw [hclass]
    norm_cast
  have hclass₂ : ((q : ℤ) % 3 = 2) ↔ q % 3 = 2 := by
    rw [hclass]
    norm_cast
  dsimp only [criticalNormalizedTerm]
  rw [hqZ]
  simp only [hclass₁, hclass₂]
  by_cases h₁ : q % 3 = 1
  · have h₂ : q % 3 ≠ 2 := by omega
    have h₀ : q % 3 ≠ 0 := by omega
    rw [if_pos h₁]
    unfold validRoot at hrw
    change (if q % 3 = 0 then _ else _) = true at hrw
    rw [if_neg h₀] at hrw
    have hmul : inflated n j = 1 * q := by simp [inflated, q, h₂]
    have htick : tick n j = 2 * j := by simp [tick, q, h₂]
    have hh := of_decide_eq_true hrw
    rw [hmul] at hh
    simpa only [Nat.cast_one, htick] using hactive 1 (by decide) hmul (by omega) hh
  · by_cases h₂ : q % 3 = 2
    · have h₀ : q % 3 ≠ 0 := by omega
      rw [if_neg h₁, if_pos h₂]
      unfold validRoot at hrw
      change (if q % 3 = 0 then _ else _) = true at hrw
      rw [if_neg h₀] at hrw
      have hmul : inflated n j = 2 * q := by simp [inflated, q, h₂]
      have htick : tick n j = 2 * j + 1 := by simp [tick, q, h₂]
      have hh := of_decide_eq_true hrw
      rw [hmul] at hh
      simpa only [Nat.cast_ofNat, htick] using hactive 2 (by decide) hmul (by omega) hh
    · rw [if_neg h₁, if_neg h₂]
      positivity

private theorem truncDen_pos (i : ℕ) : 0 < (truncDen i : ℝ) := by
  have hc : 0 < coeff (representative i) := by
    rw [coeff_nat]
    have := (criticalPotentialCoeff_bounds (representative i : ℤ)).1
    omega
  unfold truncDen denominator
  positivity

private theorem upperDen_pos (i : ℕ) : 0 < (upperDen i : ℝ) := by
  unfold upperDen
  push_cast
  exact mul_pos (truncDen_pos i) (by norm_num [tailDen])

private theorem add_fraction (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  field_simp

set_option maxHeartbeats 1000000 in
-- Exact reduction of the two presentations of the geometric remainder.
private theorem total_eq (i : ℕ) :
    (truncNum i : ℝ) / truncDen i + reflectedRemainder = (upperNum i : ℝ) / upperDen i := by
  have htD : (0 : ℝ) < tailDen := by norm_num [tailDen]
  have hD := truncDen_pos i
  have hR : reflectedRemainder = (tailNum : ℝ) / tailDen := by
    norm_num [reflectedRemainder, tailNum, tailDen]
  rw [hR]
  unfold upperNum upperDen
  push_cast
  exact add_fraction _ _ _ _ hD.ne' htD.ne'

private theorem normalized_head_le {i : ℕ} (hi : i < 81) :
    ∑ j ∈ Finset.range 40, criticalNormalizedTerm (representative i : ℤ) j ≤
      (truncNum i : ℝ) / truncDen i := by
  calc
    _ ≤ ∑ j ∈ Finset.range 40, (summand i j : ℝ) / truncDen i :=
      Finset.sum_le_sum (fun j hj => critical_piece_le hi (Finset.mem_range.mp hj))
    _ = _ := by
      rw [← Finset.sum_div]
      norm_cast

private theorem checked_upper_lt {i : ℕ} (hi : i < 81) :
    (upperNum i : ℝ) / upperDen i < 19 / 20 := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp rows_checked i (List.mem_range.mpr hi))).2
  have hhR : (20 : ℝ) * (upperNum i : ℝ) < 19 * (upperDen i : ℝ) := by exact_mod_cast hh
  exact (div_lt_div_iff₀ (upperDen_pos i) (by norm_num)).mpr
    (by simpa only [mul_comm] using hhR)

private theorem representative_of_domain {n : ℤ} (hn : InReflectedDomain n) :
    ∃ i : ℕ, i < 81 ∧ (representative i : ℤ) ≤ n ∧
      (representative i : ℤ) ≡ n [ZMOD 243] := by
  let a := (n - 4) % 243
  let r := 4 + a
  have hn₄ := hn.1
  have ha₀ : 0 ≤ a := Int.emod_nonneg _ (by decide)
  have ha₁ : a < 243 := Int.emod_lt_of_pos _ (by decide)
  have hr₁ : r ≤ n := by dsimp [r, a]; omega
  have hr : r ≡ n [ZMOD 243] := by
    change 4 + a ≡ n [ZMOD 243]
    have hr' := (Int.mod_modEq (n - 4) 243).add_left 4
    rwa [show 4 + (n - 4) = n by omega] at hr'
  have hr₃ : r % 3 = 1 := (hr.of_dvd (by decide : (3 : ℤ) ∣ 243)).eq.trans hn.2
  let i := (a / 3).toNat
  have hiZ : (i : ℤ) = a / 3 := Int.toNat_of_nonneg (by omega)
  have hir : r = (representative i : ℤ) := by
    unfold representative
    push_cast
    dsimp [r] at hr₃ ⊢
    rw [hiZ]
    omega
  refine ⟨i, by omega, ?_, ?_⟩
  · rwa [← hir]
  · rwa [← hir]

/-- The reflected potential contracts by the certified factor throughout its domain. -/
theorem critical_reflected_rate {n : ℤ} (hn : InReflectedDomain n) :
    reflectedK (103 / 200) criticalPotential n ≤ (19 / 20) * criticalPotential n := by
  obtain ⟨i, hi, hir, hmod⟩ := representative_of_domain hn
  have hhead :
      (∑ j ∈ Finset.range 40, criticalNormalizedTerm n j) ≤ (truncNum i : ℝ) / truncDen i :=
    (Finset.sum_le_sum fun j _ =>
      criticalNormalizedTerm_le_of_modEq (representative_domain i) hn hir hmod j).trans
      (normalized_head_le hi)
  have hrate : (∑ j ∈ Finset.range 40, criticalNormalizedTerm n j) + reflectedRemainder ≤
      (19 / 20 : ℝ) := by
    calc
      _ ≤ (truncNum i : ℝ) / truncDen i + reflectedRemainder := add_le_add_left hhead _
      _ = _ := total_eq i
      _ ≤ _ := (checked_upper_lt hi).le
  apply (critical_reflected_le_of_trunc hn).trans
  have hc : ENNReal.ofReal (19 / 20 : ℝ) = (19 / 20 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [← hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hrate) _

/-- The reflected potential at target four supplies the prefactor of the row tail. -/
theorem critical_reflected_four :
    reflectedK (103 / 200) criticalPotential 4 < 1 / 40 := by
  have hdom : InReflectedDomain (4 : ℤ) := ⟨by decide, by decide⟩
  have hhead : (∑ j ∈ Finset.range 40, criticalNormalizedTerm 4 j) ≤
      (truncNum 0 : ℝ) / truncDen 0 := by
    exact normalized_head_le (by decide : 0 < 81)
  have hsum : (∑ j ∈ Finset.range 40, criticalNormalizedTerm 4 j) + reflectedRemainder ≤
      (upperNum 0 : ℝ) / upperDen 0 :=
    (add_le_add_left hhead _).trans_eq (total_eq 0)
  have hroot :
      (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (reflectedRootThree : ℝ) / denominator := by
    have hh := fourth_root_bound (by decide : 1 ≤ 4) (by decide : 1 < 2)
      (by decide : 0 < denominator) (by simpa using four_checked.1)
    norm_num at hh
    exact hh
  have hpot : criticalPotential 4 ≤
      ENNReal.ofReal (((coeff 4 : ℝ) / (10 ^ 7)) *
        ((reflectedRootThree : ℝ) / denominator)) := by
    unfold criticalPotential
    have hcoeff : criticalPotentialCoeff (4 : ℤ) = coeff 4 := (coeff_nat 4).symm
    rw [hcoeff]
    apply ENNReal.ofReal_le_ofReal
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left hroot (by positivity)
  have hh : (40 : ℝ) * (coeff 4 : ℝ) * (reflectedRootThree : ℝ) * (upperNum 0 : ℝ) <
      10 ^ 7 * (denominator : ℝ) * (upperDen 0 : ℝ) := by
    exact_mod_cast four_checked.2
  have hD : (0 : ℝ) < denominator := by norm_num [denominator]
  have hU := upperDen_pos 0
  have hreal : ((upperNum 0 : ℝ) / upperDen 0) *
      (((coeff 4 : ℝ) / (10 ^ 7)) * ((reflectedRootThree : ℝ) / denominator)) <
      1 / 40 := by
    simp only [div_mul_div_comm]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    convert hh using 1 <;> ring
  calc
    _ ≤ ENNReal.ofReal ((∑ j ∈ Finset.range 40, criticalNormalizedTerm 4 j) +
        reflectedRemainder) * criticalPotential 4 := critical_reflected_le_of_trunc hdom
    _ ≤ ENNReal.ofReal ((upperNum 0 : ℝ) / upperDen 0) *
        ENNReal.ofReal (((coeff 4 : ℝ) / 10 ^ 7) *
          ((reflectedRootThree : ℝ) / denominator)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hsum) hpot
    _ < _ := by
      rw [← ENNReal.ofReal_mul (by positivity),
        show (1 / 40 : ℝ≥0∞) = ENNReal.ofReal (1 / 40 : ℝ) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal

#print axioms rows_checked
#print axioms four_checked
#print axioms critical_reflected_rate
#print axioms critical_reflected_four

end ReflectedCertificate

end CollatzShadowing.LogFloor
