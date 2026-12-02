/-
Source: PROOF_EN.md §1, formulas (5)–(6).
The row maximum is conditional on Gap z. The finite nonfair certificate
that supplies the gap at z = 103/200 is separate.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Rows
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

open scoped ENNReal NNReal

namespace CollatzShadowing.LogFloor

private theorem edge_congr {k e : ℕ} {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ (k + 1)]) :
    invEdge e y ≡ invEdge e y' [ZMOD (3 : ℤ) ^ k] := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp h
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨2 ^ e * q, ?_⟩
  have hn : (2 : ℤ) ^ e * y' - 1 =
      (2 : ℤ) ^ e * y - 1 + 3 * ((3 : ℤ) ^ k * (2 ^ e * q)) := by
    rw [hq, pow_succ]
    ring
  unfold invEdge
  rw [hn, Int.add_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]

private theorem reduce_congr {n m : ℕ} (hm : m ≤ n) {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ n]) : y ≡ y' [ZMOD (3 : ℤ) ^ m] :=
  h.of_dvd (pow_dvd_pow _ hm)

private theorem edge_test_congr {n e : ℕ} (hn : 1 ≤ n) {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ n]) :
    ((2 ^ e * y : ℤ) % 3 = 1) ↔ ((2 ^ e * y' : ℤ) % 3 = 1) := by
  have h₃ : y ≡ y' [ZMOD 3] := by simpa using reduce_congr hn h
  rw [(h₃.mul_left (2 ^ e)).eq]

/-- Words use the same zero-based exponent indices as the residue row. -/
def PrefixAdmissible : List ℕ → ℤ → Prop
  | [], _ => True
  | e :: w, y => (2 ^ (e + 1) * y) % 3 = 1 ∧ PrefixAdmissible w (invEdge (e + 1) y)

def prefixEndpoint : List ℕ → ℤ → ℤ
  | [], y => y
  | e :: w, y => prefixEndpoint w (invEdge (e + 1) y)

theorem prefix_admissible_congr (w : List ℕ) {y y' : ℤ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ w.length]) :
    PrefixAdmissible w y ↔ PrefixAdmissible w y' := by
  induction w generalizing y y' with
  | nil => rfl
  | cons e w ih =>
      rw [List.length_cons] at h
      rw [PrefixAdmissible, PrefixAdmissible, edge_test_congr (by omega) h, ih (edge_congr h)]

theorem prefix_endpoint_congr (w : List ℕ) {y y' : ℤ} {s : ℕ}
    (h : y ≡ y' [ZMOD (3 : ℤ) ^ (s + w.length)]) :
    prefixEndpoint w y ≡ prefixEndpoint w y' [ZMOD (3 : ℤ) ^ s] := by
  induction w generalizing y y' with
  | nil => simpa [prefixEndpoint] using h
  | cons e w ih =>
      simp only [List.length_cons, ← Nat.add_assoc] at h
      exact ih (edge_congr h)

private theorem row_prefix_compare (z C : ℝ≥0∞) (r m : ℕ)
    (tail : ∀ {y y' : ℤ}, y ≡ y' [ZMOD 3] → row z m y ≤ C * row z 1 y')
    {y y' : ℤ} (h : y ≡ y' [ZMOD (3 : ℤ) ^ (r + 1)]) :
    row z (m + r) y ≤ C * row z (1 + r) y' := by
  induction r generalizing y y' with
  | zero => exact tail (by simpa using h)
  | succ r ih =>
      rw [show m + (r + 1) = (m + r) + 1 by omega,
        show 1 + (r + 1) = (1 + r) + 1 by omega, row, row, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro e
      have hh := edge_test_congr (e := e + 1) (by omega) h
      by_cases he : (2 ^ (e + 1) * y : ℤ) % 3 = 1
      · rw [if_pos he, if_pos (hh.mp he), mul_left_comm]
        exact mul_le_mul_right (ih (edge_congr h)) _
      · rw [if_neg he, if_neg (mt hh.mpr he), mul_zero]

noncomputable def eps (z : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  z ^ 2 * (1 - z ^ 2) * row z j (-4)

noncomputable def gapCut (z : ℝ≥0∞) (s : ℕ) : ℝ≥0∞ :=
  z + z ^ 2 + ∑ j ∈ Finset.Icc 2 s, eps z j

def Gap (z : ℝ≥0∞) : Prop := ∃ γ < 1, ∀ s, gapCut z s ≤ γ

private theorem sum_Icc_succ {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.Icc 2 (s + 1), f j) = (∑ j ∈ Finset.Icc 2 s, f j) + f (s + 1) := by
  have h : Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private theorem gapCut_succ (z : ℝ≥0∞) {s : ℕ} (hs : 1 ≤ s) :
    gapCut z (s + 1) = gapCut z s + eps z (s + 1) := by
  simp only [gapCut, sum_Icc_succ hs, add_assoc]

private theorem gapCut_one (z : ℝ≥0∞) : gapCut z 1 = z + z ^ 2 := by
  simp [gapCut]

private theorem neg_row_mono (z : ℝ≥0∞) :
    Monotone (fun k : ℕ => row z k (-1)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [row_neg_one]
  exact le_add_right le_rfl

private theorem row_finite (z : ℝ≥0∞) (hz : z < 1) (k : ℕ) :
    (∑' n : ℕ, z ^ n) ^ k < ⊤ := by
  rw [ENNReal.tsum_geometric]
  apply (ENNReal.pow_ne_top _).lt_top
  exact ENNReal.inv_ne_top.mpr (by simpa [tsub_eq_zero_iff_le] using hz.not_ge)

private theorem row_class_not_two (z : ℝ≥0∞) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ x, row z m x ≤ row z m (-1)) {u : ℤ} (hu : u % 3 ≠ 2) :
    row z m u ≤ z * row z m (-1) := by
  by_cases hu₁ : u % 3 = 1
  · rw [row_class_one z hm hu₁]
    exact mul_le_mul_right (hmax _) _
  · rw [row_zero_of_three_dvd z hm (Int.dvd_of_emod_eq_zero (by omega))]
    exact zero_le _

private theorem row_compare_depth_one (z : ℝ≥0∞) (hz : z < 1) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ x, row z m x ≤ row z m (-1)) {u u' : ℤ} (hu : u ≡ u' [ZMOD 3]) :
    row z m u ≤ ((1 - z ^ 2) * row z m (-1)) * row z 1 u' := by
  have hz₂ : z ^ 2 < 1 := by
    calc
      z ^ 2 = z * z := pow_two _
      _ ≤ z * 1 := mul_le_mul_right hz.le _
      _ < 1 := by simpa using hz
  have hnorm : (1 - z ^ 2) * (∑' n : ℕ, z ^ (2 * n)) = 1 := by
    simp only [pow_mul, ENNReal.tsum_geometric]
    apply ENNReal.mul_inv_cancel
    · simpa [tsub_eq_zero_iff_le] using hz₂.not_ge
    · exact (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  rw [row_one z u', ← hu.eq]
  split_ifs with h₂ h₁
  · calc
      row z m u ≤ row z m (-1) := hmax _
      _ = ((1 - z ^ 2) * row z m (-1)) * (∑' n : ℕ, z ^ (2 * n)) := by
        rw [mul_comm (1 - z ^ 2), mul_assoc, hnorm, mul_one]
  · calc
      row z m u ≤ z * row z m (-1) := row_class_not_two z hm hmax h₂
      _ = ((1 - z ^ 2) * row z m (-1)) * (z * ∑' n : ℕ, z ^ (2 * n)) := by
        calc
          _ = (z * row z m (-1)) * 1 := by simp
          _ = (z * row z m (-1)) * ((1 - z ^ 2) * ∑' n : ℕ, z ^ (2 * n)) := by
            rw [hnorm]
          _ = _ := by ac_rfl
  · rw [row_zero_of_three_dvd z hm (Int.dvd_of_emod_eq_zero (by omega)), mul_zero]

/-- Exact valuation at y + 1, expressed by its two residue tests. -/
def AtNegOneDepth (y : ℤ) (s : ℕ) : Prop :=
  (y ≡ -1 [ZMOD (3 : ℤ) ^ s]) ∧ ¬ (y ≡ -1 [ZMOD (3 : ℤ) ^ (s + 1)])

private theorem first_parent_exact_depth {y : ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hy : AtNegOneDepth y s) : AtNegOneDepth (invEdge 1 y) (s - 1) := by
  have hy₀ : y ≡ -1 [ZMOD 3] := by simpa using reduce_congr hs hy.1
  have hy₂ : y % 3 = 2 := hy₀.eq
  have hid : 3 * invEdge 1 y + 1 = 2 * y := by unfold invEdge; rw [pow_one]; omega
  constructor
  · have hh := edge_congr (e := 1) (k := s - 1)
      (by simpa only [show s - 1 + 1 = s by omega] using hy.1)
    simpa only [invEdge_one_neg_one] using hh
  · intro h
    rw [show s - 1 + 1 = s by omega] at h
    have hh := (Int.ModEq.mul_left' (c := (3 : ℤ)) h).add_right 1
    rw [hid, show 3 * (-1 : ℤ) + 1 = -2 by decide, ← pow_succ'] at hh
    have hcop := (by decide : Nat.Coprime 3 2).pow_left (s + 1)
    have hg : Int.gcd ((3 : ℤ) ^ (s + 1)) 2 = 1 := by exact_mod_cast hcop.gcd_eq_one
    apply hy.2
    have hh' : (2 : ℤ) * y ≡ 2 * (-1) [ZMOD (3 : ℤ) ^ (s + 1)] := hh
    simpa [hg] using Int.ModEq.cancel_left_div_gcd (by positivity) hh'

private theorem base_row_max (z : ℝ≥0∞) (hz : z < 1) (y : ℤ) :
    row z 1 y ≤ row z 1 (-1) := by
  rw [row_one z y, row_one z (-1), if_pos (by decide : (-1 : ℤ) % 3 = 2)]
  split_ifs
  · exact le_rfl
  · exact mul_le_of_le_one_left (zero_le _) hz.le
  · exact zero_le _

private theorem max_and_type_bound (z : ℝ≥0∞) (hz : z < 1) (hg : Gap z) (k : ℕ)
    (hk : 1 ≤ k) :
    (∀ y, row z k y ≤ row z k (-1)) ∧
    (∀ (y : ℤ) (s : ℕ), 1 ≤ s → s < k → AtNegOneDepth y s →
      row z k y ≤ row z k (-1) * gapCut z s) := by
  obtain ⟨γ, hγ, hcut⟩ := hg
  have hgap (s : ℕ) : gapCut z s < 1 := (hcut s).trans_lt hγ
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk₁ : k = 1
      · subst k
        exact ⟨base_row_max z hz, fun y s hs hsk _ => by omega⟩
      have hk₂ : 2 ≤ k := by omega
      let M : ℝ≥0∞ := ⨆ y : ℤ, row z k y
      have hM (y : ℤ) : row z k y ≤ M := le_iSup (fun y : ℤ => row z k y) y
      have hMfin : M ≠ ⊤ :=
        (lt_of_le_of_lt (iSup_le (row_le_geom z k)) (row_finite z hz k)).ne
      have hprev := (ih (k - 1) (by omega) (by omega)).1
      have hneg : row z (k - 1) (-1) ≤ row z k (-1) := neg_row_mono z (by omega)
      have s_one {y : ℤ} (hy : AtNegOneDepth y 1) :
          row z k y ≤ (z + z ^ 2) * M := by
        have hpar := (first_parent_exact_depth (by decide : 1 ≤ 1) hy).2
        have h₂ : y % 3 = 2 := hy.1.eq
        rw [row_class_two z hk h₂, add_mul]
        apply add_le_add
        · have hb := row_class_not_two z (by omega) hprev
              (u := invEdge 1 y) (fun h => hpar (by simpa [Int.ModEq] using h))
          exact hb.trans (mul_le_mul_right (hneg.trans (hM _)) _)
        · exact mul_le_mul_right (hM _) _
      have s_more {y : ℤ} {s : ℕ} (hs : 2 ≤ s) (hsk : s < k) (hy : AtNegOneDepth y s) :
          row z k y ≤ row z k (-1) * gapCut z s := by
        have hy₃ : y ≡ -1 [ZMOD 3] := by simpa using reduce_congr (show 1 ≤ s by omega) hy.1
        rw [row_class_two z hk (show y % 3 = 2 from hy₃.eq)]
        have hpar := (ih (k - 1) (by omega) (by omega)).2 (invEdge 1 y) (s - 1)
          (by omega) (by omega) (first_parent_exact_depth (by omega) hy)
        let m := k - s + 1
        have hm₁ : 1 ≤ m := by dsimp [m]; omega
        have hmk : m < k := by dsimp [m]; omega
        let C := (1 - z ^ 2) * row z m (-1)
        have hprefix := row_prefix_compare z C (s - 1) m
          (row_compare_depth_one z hz hm₁ (ih m hmk hm₁).1)
          (show 4 * y ≡ -4 [ZMOD (3 : ℤ) ^ (s - 1 + 1)] from by
            simpa only [show s - 1 + 1 = s by omega] using hy.1.mul_left 4)
        rw [show m + (s - 1) = k by dsimp [m]; omega,
          show 1 + (s - 1) = s by omega] at hprefix
        have hε : z ^ 2 * row z k (4 * y) ≤ row z k (-1) * eps z s := calc
          _ ≤ z ^ 2 * (C * row z s (-4)) := mul_le_mul_right hprefix _
          _ = row z m (-1) * eps z s := by unfold C eps; ac_rfl
          _ ≤ _ := mul_le_mul_left (neg_row_mono z hmk.le) _
        have hsum : gapCut z s = gapCut z (s - 1) + eps z s := by
          simpa only [show s - 1 + 1 = s by omega] using gapCut_succ z (s := s - 1) (by omega)
        rw [hsum, mul_add]
        exact add_le_add (hpar.trans (mul_le_mul_left hneg _)) hε
      have ht (y : ℤ) (hy : y % 3 = 2) :
          row z k y ≤ max (row z k (-1)) ((z + z ^ 2) * M) := by
        by_cases heq : y ≡ -1 [ZMOD (3 : ℤ) ^ k]
        · exact (row_periodic z k heq).le.trans (le_max_left ..)
        · let P := fun j : ℕ => ¬ (y ≡ -1 [ZMOD (3 : ℤ) ^ j])
          have hex : ∃ j, P j := ⟨k, heq⟩
          let j := Nat.find hex
          have hjk : j ≤ k := Nat.find_min' hex heq
          have hj₁ : 1 < j := by
            by_contra hn
            have hh : y ≡ -1 [ZMOD (3 : ℤ) ^ 1] := hy
            exact Nat.find_spec hex (reduce_congr (by omega) hh)
          have hjpos : 1 ≤ j - 1 := by omega
          have hjnot : AtNegOneDepth y (j - 1) := by
            refine ⟨?_, ?_⟩
            · exact not_not.mp (Nat.find_min hex (by omega : j - 1 < Nat.find hex))
            · rw [show j - 1 + 1 = j by omega]
              exact Nat.find_spec hex
          by_cases hj : j - 1 = 1
          · exact (s_one (hj ▸ hjnot)).trans (le_max_right ..)
          · exact (s_more (by omega) (by omega) hjnot).trans
              ((mul_le_of_le_one_right (zero_le _) (hgap _).le).trans (le_max_left ..))
      have hall (y : ℤ) : row z k y ≤ max (row z k (-1)) (max ((z + z ^ 2) * M) (z * M)) := by
        by_cases hy₂ : y % 3 = 2
        · exact (ht y hy₂).trans (max_le_max_left _ (le_max_left ..))
        by_cases hy₁ : y % 3 = 1
        · rw [row_class_one z hk hy₁]
          exact (mul_le_mul_right (hM _) z).trans ((le_max_right ..).trans (le_max_right ..))
        · rw [row_zero_of_three_dvd z hk (Int.dvd_of_emod_eq_zero (by omega))]
          exact zero_le _
      have hcoeff : z + z ^ 2 < 1 := by simpa only [gapCut_one] using hgap 1
      have hfinal : M ≤ row z k (-1) := by
        by_contra hn
        have hm : row z k (-1) < M := lt_of_not_ge hn
        have hMpos : M ≠ 0 := (lt_of_le_of_lt (zero_le _) hm).ne'
        have hsmall (a : ℝ≥0∞) (ha : a < 1) : a * M < M := by
          simpa using ENNReal.mul_lt_mul_left hMpos hMfin ha
        exact (not_lt_of_ge (iSup_le hall))
          (max_lt hm (max_lt (hsmall _ hcoeff) (hsmall _ hz)))
      refine ⟨fun y => (hM y).trans hfinal, ?_⟩
      intro y s hs hsk hy
      by_cases hs' : s = 1
      · subst s
        rw [gapCut_one, mul_comm]
        exact (s_one hy).trans (mul_le_mul_right hfinal _)
      · exact s_more (by omega) hsk hy

theorem row_le_max {z : ℝ≥0∞} (_hz₀ : 0 < z) (hz : z < 1) (hg : Gap z)
    {k : ℕ} (hk : 1 ≤ k) (y : ℤ) :
    row z k y ≤ row z k (-1) :=
  (max_and_type_bound z hz hg k hk).1 y

theorem row_type_two_bound {z : ℝ≥0∞} (_hz₀ : 0 < z) (hz : z < 1) (hg : Gap z)
    {k s : ℕ} {y : ℤ} (hs : 1 ≤ s) (hsk : s < k) (hy : AtNegOneDepth y s) :
    row z k y ≤ row z k (-1) * (z + z ^ 2 + ∑ j ∈ Finset.Icc 2 s, eps z j) :=
  (max_and_type_bound z hz hg k (by omega)).2 y s hs hsk hy

private theorem neg_one_sum (z : ℝ≥0∞) (k : ℕ) (hk : 1 ≤ k) :
    row z k (-1) = (∑' n : ℕ, z ^ (2 * n)) + z ^ 2 * ∑ j ∈ Finset.Icc 2 k, row z j (-4) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h : k = 0
      · subst k
        rw [row_one, if_pos (by decide : (-1 : ℤ) % 3 = 2)]
        simp
      · rw [row_neg_one, ih (by omega), sum_Icc_succ (by omega), mul_add, add_assoc]

theorem sup_row_le {z : ℝ≥0∞} (hz₀ : 0 < z) (hz : z < 1) (hg : Gap z)
    {k : ℕ} (hk : 1 ≤ k) (y : ℤ) :
    row z k y ≤ (∑' n : ℕ, z ^ (2 * n)) + z ^ 2 * ∑ j ∈ Finset.Icc 2 k, row z j (-4) :=
  (row_le_max hz₀ hz hg hk y).trans_eq (neg_one_sum z k hk)

/-- Convert the gap condition into an all-depth strict row envelope. -/
theorem row_lt_of_gap_and_comparison {z C : ℝ≥0∞}
    (hz₀ : 0 < z) (hz : z < 1) (hg : Gap z)
    (hC : 2 ≤ (1 - z ^ 2) * C + z + z ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (y : ℤ) :
    row z k y < C := by
  have hz₂ : z ^ 2 < 1 := by
    calc
      z ^ 2 = z * z := pow_two _
      _ ≤ z * 1 := mul_le_mul_right hz.le _
      _ < 1 := by simpa using hz
  have hnorm : (1 - z ^ 2) * (∑' n : ℕ, z ^ (2 * n)) = 1 := by
    simp only [pow_mul, ENNReal.tsum_geometric]
    apply ENNReal.mul_inv_cancel
    · simpa [tsub_eq_zero_iff_le] using hz₂.not_ge
    · exact (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
  have hf :
      (1 - z ^ 2) * (z ^ 2 * ∑ j ∈ Finset.Icc 2 k, row z j (-4)) =
        ∑ j ∈ Finset.Icc 2 k, eps z j := by
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eps, mul_comm (1 - z ^ 2)]
  have heq : (1 - z ^ 2) * row z k (-1) + z + z ^ 2 = 1 + gapCut z k := by
    rw [neg_one_sum z k hk, mul_add, hnorm, hf]
    unfold gapCut
    ac_rfl
  obtain ⟨γ, hγ, hgap⟩ := hg
  have hlt : 1 + gapCut z k < 2 := by
    simpa [one_add_one_eq_two] using ENNReal.add_lt_add_left (by simp : (1 : ℝ≥0∞) ≠ ⊤) ((hgap k).trans_lt hγ)
  have hc : row z k (-1) < C := by
    by_contra hn
    have hm : (1 - z ^ 2) * C ≤ (1 - z ^ 2) * row z k (-1) :=
      mul_le_mul_right (le_of_not_gt hn) _
    have ha := add_le_add (add_le_add hm (le_refl z)) (le_refl (z ^ 2))
    exact (not_lt_of_ge hC) ((ha.trans_eq heq).trans_lt hlt)
  exact (row_le_max hz₀ hz ⟨γ, hγ, hgap⟩ hk y).trans_lt hc

theorem critical_row_lt_five_thirds (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (k : ℕ) (y : ℤ) : row ((103 : ℝ≥0∞) / 200) k y < 5 / 3 := by
  have htilt : ENNReal.ofReal (103 / 200 : ℝ) = (103 / 200 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hbound : ENNReal.ofReal (5 / 3 : ℝ) = (5 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hpos : (0 : ℝ≥0∞) < 103 / 200 := by
    rw [← htilt, ← ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hlt : (103 / 200 : ℝ≥0∞) < 1 := by
    rw [← htilt, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hc : (2 : ℝ≥0∞) ≤ (1 - ((103 : ℝ≥0∞) / 200) ^ 2) * (5 / 3) +
      (103 / 200) + ((103 : ℝ≥0∞) / 200) ^ 2 := by
    have hh := ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤
      (1 - (103 / 200 : ℝ) ^ 2) * (5 / 3) + (103 / 200) + (103 / 200 : ℝ) ^ 2 by norm_num)
    simpa (disch := norm_num) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_sub,
      ENNReal.ofReal_pow, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, htilt, hbound] using hh
  cases k with
  | zero =>
      rw [row, ← hbound, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  | succ k => exact row_lt_of_gap_and_comparison hpos hlt hgap hc (by omega) y

#print axioms row_lt_of_gap_and_comparison
#print axioms critical_row_lt_five_thirds
#print axioms prefix_admissible_congr
#print axioms prefix_endpoint_congr
#print axioms row_le_max
#print axioms row_type_two_bound
#print axioms sup_row_le

end CollatzShadowing.LogFloor
