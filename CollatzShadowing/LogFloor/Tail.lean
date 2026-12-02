/-
Source: PROOF_EN.md §2, the positive-target tail estimate.
At fixed total exponent, distinct exact words give distinct positive sources.
The height bound on these sources gives a counting bound before the tilt.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Operator
import CollatzShadowing.JointAtomDictionary
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

open scoped ENNReal NNReal

namespace CollatzShadowing.LogFloor

abbrev InverseWord (k : ℕ) := Fin k → ℕ

def wordTotal {k : ℕ} (w : InverseWord k) : ℕ := ∑ i, (w i + 1)

def sourceOf : (k : ℕ) → InverseWord k → ℕ → Option ℕ
  | 0, _, y => some y
  | k + 1, w, y => if Admissible (w 0 + 1) y then
      sourceOf k (Fin.tail w) (parent (w 0 + 1) y) else none

private theorem parent_affine {e y : ℕ} (h : Admissible e y) :
    3 * parent e y + 1 = 2 ^ e * y := by
  have hm := h.1
  unfold parent
  omega

private theorem wordTotal_cons {k : ℕ} (e : ℕ) (w : InverseWord k) :
    wordTotal (Fin.cons e w) = e + 1 + wordTotal w := by
  unfold wordTotal
  rw [Fin.sum_univ_succ]
  rfl

theorem wordTotal_ge {k : ℕ} (w : InverseWord k) : k ≤ wordTotal w := by
  unfold wordTotal
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by omega

theorem sourceOf_pos_and_height {k y x : ℕ} (hy : IsUnitOdd y) (w : InverseWord k)
    (hx : sourceOf k w y = some x) :
    0 < x ∧ 3 ^ k * x ≤ 2 ^ wordTotal w * y := by
  induction k generalizing y x with
  | zero =>
      have hxy : x = y := by simpa [sourceOf, eq_comm] using hx
      subst x
      exact ⟨by have := hy.1; omega, by simp [wordTotal]⟩
  | succ k ih =>
      rw [sourceOf] at hx
      split_ifs at hx with ha
      have ⟨hp, hh⟩ := ih ha.2 (Fin.tail w) hx
      have he := parent_affine ha
      refine ⟨hp, ?_⟩
      change 3 ^ (k + 1) * x ≤ 2 ^ wordTotal w * y
      have ht : wordTotal w = w 0 + 1 + wordTotal (Fin.tail w) := by
        unfold wordTotal
        exact Fin.sum_univ_succ _
      rw [ht, pow_add (2 : ℕ) (w 0 + 1) (wordTotal (Fin.tail w)), pow_succ (3 : ℕ) k]
      calc
        _ = 3 * (3 ^ k * x) := by ac_rfl
        _ ≤ 3 * (2 ^ wordTotal (Fin.tail w) * parent (w 0 + 1) y) :=
          Nat.mul_le_mul_left _ hh
        _ = 2 ^ wordTotal (Fin.tail w) * (3 * parent (w 0 + 1) y) := by ac_rfl
        _ ≤ 2 ^ wordTotal (Fin.tail w) * (2 ^ (w 0 + 1) * y) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ac_rfl

theorem sourceOf_exact {k y x : ℕ} (hy : IsUnitOdd y) (w : InverseWord k)
    (hx : sourceOf k w y = some x) :
    (S^[k]) x = y := by
  induction k generalizing y x with
  | zero => simpa [sourceOf, eq_comm] using hx
  | succ k ih =>
      rw [sourceOf] at hx
      split_ifs at hx with ha
      have hodd : Odd y := ⟨y / 2, by have := hy.1; omega⟩
      have step := (actual_connector (by omega) hodd (parent_affine ha)).2.2.2
      rw [Function.iterate_succ_apply', ih ha.2 (Fin.tail w) hx]
      exact step

theorem sourceOf_injective {k y x : ℕ} (hy : IsUnitOdd y) (w w' : InverseWord k)
    (hx : sourceOf k w y = some x) (hx' : sourceOf k w' y = some x) :
    w = w' := by
  induction k generalizing y x with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
      rw [sourceOf] at hx hx'
      split_ifs at hx with hw
      split_ifs at hx' with hw'
      have hodd : Odd y := ⟨y / 2, by have := hy.1; omega⟩
      have he := (actual_connector (by omega) hodd (parent_affine hw)).2.2.1
      have he' := (actual_connector (by omega) hodd (parent_affine hw')).2.2.1
      have hpar := (sourceOf_exact hw.2 (Fin.tail w) hx).symm.trans
        (sourceOf_exact hw'.2 (Fin.tail w') hx')
      have hhead : w 0 = w' 0 := by rw [hpar, he'] at he; omega
      have htail : Fin.tail w = Fin.tail w' := by
        apply ih hw.2 (Fin.tail w) (Fin.tail w') hx
        simpa [hhead] using hx'
      funext i
      refine Fin.cases hhead (fun j => ?_) i
      exact congrFun htail j

noncomputable def depthApply (h : ℕ → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0 => h
  | k + 1 => K (depthApply h k)

noncomputable def pathTerm (h : ℕ → ℝ≥0∞) {k : ℕ} (w : InverseWord k) (y : ℕ) : ℝ≥0∞ :=
  match sourceOf k w y with
  | none => 0
  | some x => ((3 : ℝ≥0∞) ^ k / 2 ^ wordTotal w) * h x

private theorem scale_inverse_powers (e d k : ℕ) :
    (3 / 2 ^ e : ℝ≥0∞) * (3 ^ k / 2 ^ d) = 3 ^ (k + 1) / 2 ^ (e + d) := by
  rw [pow_succ, pow_add]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
    (Or.inl (ENNReal.pow_ne_top (by simp)))]
  ac_rfl

theorem depthApply_eq_sum (h : ℕ → ℝ≥0∞) (k y : ℕ) :
    depthApply h k y = ∑' w : InverseWord k, pathTerm h w y := by
  induction k generalizing y with
  | zero =>
      haveI : Unique (InverseWord 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
      simp [depthApply, pathTerm, sourceOf, wordTotal]
  | succ k ih =>
      rw [depthApply, K, ← (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
      apply tsum_congr
      intro e
      by_cases ha : Admissible (e + 1) y
      · rw [KTerm, if_pos ha, ih, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro w
        change (3 / 2 ^ (e + 1) : ℝ≥0∞) * pathTerm h w (parent (e + 1) y) =
          pathTerm h (Fin.cons e w) y
        unfold pathTerm
        rw [sourceOf, Fin.cons_zero, Fin.tail_cons, if_pos ha, wordTotal_cons]
        split
        · simp
        · rw [← mul_assoc, scale_inverse_powers]
      · rw [KTerm, if_neg ha]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro w
        change pathTerm h (Fin.cons e w) y = 0
        simp [pathTerm, sourceOf, ha]

private theorem word_moment (a : ℝ≥0∞) (k : ℕ) :
    (∑' w : InverseWord k, a ^ wordTotal w) = (a * (1 - a)⁻¹) ^ k := by
  induction k with
  | zero =>
      haveI : Unique (InverseWord 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => Subsingleton.elim _ _⟩
      simp [wordTotal]
  | succ k ih =>
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
      change (∑' (e : ℕ) (w : InverseWord k), a ^ wordTotal (Fin.cons e w)) = _
      simp only [wordTotal_cons, pow_add, ENNReal.tsum_mul_left, ih,
        ENNReal.tsum_mul_right, ENNReal.tsum_geometric, pow_succ']

private theorem total_fiber_bound {k y : ℕ} (hy : IsUnitOdd y) (d : ℕ) :
    (∑' w : wordTotal (k := k) ⁻¹' {d}, pathTerm (fun _ => 1) w.1 y) ≤ y := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let src (w : wordTotal (k := k) ⁻¹' ({d} : Set ℕ)) :=
    (sourceOf k w.1 y).getD 0
  let good := s.filter fun w => ∃ x, sourceOf k w.1 y = some x
  have hsum : (∑ w ∈ s, pathTerm (fun _ => 1) w.1 y) =
      ∑ w ∈ good, ((3 : ℝ≥0∞) ^ k / 2 ^ d) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    have hd : wordTotal w.1 = d := w.2
    cases hx : sourceOf k w.1 y <;> simp [pathTerm, hx, hd]
  have hsrc (w : wordTotal (k := k) ⁻¹' ({d} : Set ℕ)) (hw : w ∈ good) :
      sourceOf k w.1 y = some (src w) := by
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hw).2
    simp [src, hx]
  have hcard : good.card ≤ (2 ^ d * y) / 3 ^ k := by
    have hc : good.card = (good.image src).card := by
      symm
      apply Finset.card_image_of_injOn
      intro w hw w' hw' he
      apply Subtype.ext
      exact sourceOf_injective hy w.1 w'.1 (hsrc _ hw) (he ▸ hsrc _ hw')
    rw [hc, ← show (Finset.Icc 1 (2 ^ d * y / 3 ^ k)).card = 2 ^ d * y / 3 ^ k by simp]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have hh := sourceOf_pos_and_height hy w.1 (hsrc _ hw)
    rw [show wordTotal w.1 = d from w.2] at hh
    exact Finset.mem_Icc.mpr ⟨hh.1, (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by simpa only [Nat.mul_comm] using hh.2)⟩
  have hcount : 3 ^ k * good.card ≤ 2 ^ d * y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ k)).mp at hcard
    simpa only [Nat.mul_comm] using hcard
  have hcast : ((3 : ℝ≥0∞) ^ k) * (good.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d * (y : ℝ≥0∞) := by
    exact_mod_cast hcount
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm (good.card : ℝ≥0∞),
    ← ENNReal.mul_div_right_comm]
  rw [ENNReal.div_le_iff_le_mul (Or.inl (pow_ne_zero _ (by norm_num)))
    (Or.inl (ENNReal.pow_ne_top (by simp)))]
  simpa only [mul_comm] using hcast

private theorem early_total_le {k y : ℕ} (hy : IsUnitOdd y) :
    (∑' w : InverseWord k,
      if wordTotal w < 7 * k then pathTerm (fun _ => 1) w y else 0) ≤ ((6 * k * y : ℕ) : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_fiberwise _ (wordTotal (k := k))]
  let s := Finset.Ico k (7 * k)
  have hc : ∀ d : ℕ,
      (∑' w : wordTotal (k := k) ⁻¹' {d},
        if wordTotal w.1 < 7 * k then pathTerm (fun _ => 1) w.1 y else 0) ≤
          if d ∈ s then (y : ℝ≥0∞) else 0 := by
    intro d
    by_cases hd : d ∈ s
    · rw [if_pos hd]
      refine le_trans (ENNReal.tsum_le_tsum ?_) (total_fiber_bound hy d)
      intro w
      split_ifs
      · exact le_rfl
      · exact zero_le _
    · rw [if_neg hd]
      apply le_of_eq (ENNReal.tsum_eq_zero.mpr ?_)
      intro w
      have hw : wordTotal w.1 = d := w.2
      have hdk : k ≤ d := hw ▸ wordTotal_ge w.1
      have hbig : ¬ d < 7 * k := fun h => hd (Finset.mem_Ico.mpr ⟨hdk, h⟩)
      simp [hw, hbig]
  refine (ENNReal.tsum_le_tsum hc).trans_eq ?_
  have hi : (∑' d : ℕ, if d ∈ s then (y : ℝ≥0∞) else 0) = ∑ _ ∈ s, (y : ℝ≥0∞) := by
    calc
      _ = ∑' d : ℕ, Set.indicator (↑s : Set ℕ) (fun _ => (y : ℝ≥0∞)) d := by
        apply tsum_congr
        intro d
        simp [Set.indicator]
      _ = _ := by
        rw [← tsum_subtype]
        exact Finset.tsum_subtype s (fun _ : ℕ => (y : ℝ≥0∞))
  rw [hi, Finset.sum_const, nsmul_eq_mul, show s.card = 6 * k by simp [s]; omega]
  push_cast
  rfl

private theorem coe_two_thirds : ENNReal.ofReal (2 / 3 : ℝ) = (2 / 3 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private theorem coe_three_fourths : ENNReal.ofReal (3 / 4 : ℝ) = (3 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

private theorem half_factor : (2 : ℝ≥0∞)⁻¹ = (3 / 4) * (2 / 3) := by
  calc
    _ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    _ = ENNReal.ofReal ((3 / 4 : ℝ) * (2 / 3)) := by congr 1; norm_num
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num), coe_three_fourths, coe_two_thirds]

private theorem late_total_le (k y : ℕ) :
    (∑' w : InverseWord k,
      if 7 * k ≤ wordTotal w then pathTerm (fun _ => 1) w y else 0) ≤ 1 := by
  have hr : (3 / 4 : ℝ≥0∞) ≤ 1 := by
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; norm_num)
  have hw (w : InverseWord k) :
      (if 7 * k ≤ wordTotal w then pathTerm (fun _ => 1) w y else 0) ≤
        (3 ^ k * (3 / 4) ^ (7 * k) : ℝ≥0∞) * (2 / 3) ^ wordTotal w := by
    split_ifs with h
    · unfold pathTerm
      split
      · exact zero_le _
      · rw [mul_one, div_eq_mul_inv, ENNReal.inv_pow, half_factor, mul_pow, ← mul_assoc]
        exact mul_le_mul_left (mul_le_mul_right
          (pow_le_pow_right_of_le_one' hr h) _) _
    · exact zero_le _
  refine (ENNReal.tsum_le_tsum hw).trans ?_
  have hm : (2 / 3 : ℝ≥0∞) * (1 - 2 / 3)⁻¹ = 2 := by
    calc
      _ = ENNReal.ofReal ((2 / 3 : ℝ) * (1 - 2 / 3)⁻¹) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_sub 1 (by norm_num), ENNReal.ofReal_one, coe_two_thirds]
      _ = _ := by norm_num
  have hconst : (3 * (3 / 4) ^ 7 * 2 : ℝ≥0∞) ≤ 1 := by
    calc
      _ = ENNReal.ofReal (3 * (3 / 4 : ℝ) ^ 7 * 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (by norm_num), coe_three_fourths]
        simp
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by norm_num)
      _ = _ := ENNReal.ofReal_one
  rw [ENNReal.tsum_mul_left, word_moment, hm, pow_mul, ← mul_pow, ← mul_pow]
  exact pow_le_one₀ (zero_le _) hconst

theorem fixed_target_tail {k y : ℕ} (_hk : 1 ≤ k) (hy : IsUnitOdd y) :
    depthApply (fun _ => 1) k y ≤ (((6 * k + 2) * y + 1 : ℕ) : ℝ≥0∞) := by
  rw [depthApply_eq_sum]
  have hsplit :
      (∑' w : InverseWord k, pathTerm (fun _ => 1) w y) =
        (∑' w : InverseWord k,
          if wordTotal w < 7 * k then pathTerm (fun _ => 1) w y else 0) +
        (∑' w : InverseWord k,
          if 7 * k ≤ wordTotal w then pathTerm (fun _ => 1) w y else 0) := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro w
    rcases lt_or_ge (wordTotal w) (7 * k) with h | h <;> simp [h, not_le_of_gt, not_lt_of_ge]
  rw [hsplit]
  refine (add_le_add (early_total_le hy) (late_total_le k y)).trans ?_
  exact_mod_cast (show 6 * k * y + 1 ≤ (6 * k + 2) * y + 1 by rw [Nat.add_mul]; omega)

#print axioms sourceOf_pos_and_height
#print axioms sourceOf_exact
#print axioms sourceOf_injective
#print axioms depthApply_eq_sum
#print axioms fixed_target_tail

end CollatzShadowing.LogFloor
