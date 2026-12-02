/-
Source: PROOF_EN.md §1, from the bounds at -4 in formula (3) to formula (4).
The finite head and the reflected potential bounds are explicit inputs.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GapCertificate
import CollatzShadowing.LogFloor.RowMaximum
import CollatzShadowing.LogFloor.ReflectedRows

open scoped ENNReal

namespace CollatzShadowing.LogFloor

theorem critical_gap_of_head_and_tail
    (head : ∑ j ∈ Finset.Icc 2 10, row ((103 : ℝ≥0∞) / 200) j (-4) ≤ 153 / 250)
    (tail : ∀ j : ℕ, row ((103 : ℝ≥0∞) / 200) (j + 11) (-4) ≤
      (1 / 40 : ℝ≥0∞) * (19 / 20) ^ j) :
    Gap ((103 : ℝ≥0∞) / 200) := by
  let z : ℝ≥0∞ := 103 / 200
  let r : ℝ≥0∞ := 19 / 20
  let f (j : ℕ) := if 2 ≤ j then row z j (-4) else 0
  have hhead : (∑ j ∈ Finset.range 11, f j) ≤ (153 / 250 : ℝ≥0∞) := by
    have hh : (Finset.range 11).filter (fun j => 2 ≤ j) = Finset.Icc 2 10 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    simpa [f, ← Finset.sum_filter, hh] using head
  have htail : (∑' j : ℕ, f (j + 11)) ≤ (1 / 40 : ℝ≥0∞) * (1 - r)⁻¹ := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    simp only [f, if_pos (by omega : 2 ≤ j + 11)]
    exact tail j
  have hall : (∑' j : ℕ, f j) ≤ (153 / 250 : ℝ≥0∞) + (1 / 40 : ℝ≥0∞) * (1 - r)⁻¹ := by
    have hs : Summable (fun i : ℕ => f (i + 11)) := ENNReal.summable
    exact (hs.sum_add_tsum_nat_add' (f := f) (k := 11)).symm.le.trans
      (add_le_add hhead htail)
  let γ : ℝ≥0∞ := z + z ^ 2 + z ^ 2 * (1 - z ^ 2) *
    (153 / 250 + (1 / 40) * (1 - r)⁻¹)
  have hc : γ = ENNReal.ofReal (199386467541 / 200000000000 : ℝ) := by
    have hz : ENNReal.ofReal (103 / 200 : ℝ) = z := by
      unfold z
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have hr : ENNReal.ofReal (19 / 20 : ℝ) = r := by
      unfold r
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have hh : ENNReal.ofReal
        ((103 / 200 : ℝ) + (103 / 200 : ℝ) ^ 2 + (103 / 200 : ℝ) ^ 2 *
          (1 - (103 / 200 : ℝ) ^ 2) * (153 / 250 + (1 / 40) * (1 - 19 / 20)⁻¹)) = γ := by
      simp (disch := norm_num) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
        ENNReal.ofReal_sub, ENNReal.ofReal_inv_of_pos, hz, hr, ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos, ENNReal.ofReal_ofNat, γ]
    rw [← hh]
    congr 1
    norm_num
  have hγ : γ < 1 := by
    rw [hc, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  refine ⟨γ, hγ, ?_⟩
  intro s
  have hpartial : (∑ j ∈ Finset.Icc 2 s, row z j (-4)) ≤
      (153 / 250 : ℝ≥0∞) + (1 / 40 : ℝ≥0∞) * (1 - r)⁻¹ := by
    have hb : (∑ j ∈ Finset.Icc 2 s, row z j (-4)) = ∑ j ∈ Finset.Icc 2 s, f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (if_pos (Finset.mem_Icc.mp hj).1).symm
    rw [hb]
    exact (ENNReal.sum_le_tsum _).trans hall
  simp only [gapCut, eps, γ, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_right hpartial _)

/-- The four estimates in (3) suffice for the critical gap. -/
theorem critical_gap_of_reflected (V : ℤ → ℝ≥0∞)
    (head : ∑ j ∈ Finset.Icc 2 10, row ((103 : ℝ≥0∞) / 200) j (-4) ≤ 153 / 250)
    (initial : ∀ n, InReflectedDomain n → row ((103 : ℝ≥0∞) / 200) 10 (-n) ≤ V n)
    (rate : ∀ n, InReflectedDomain n →
      reflectedK ((103 : ℝ≥0∞) / 200) V n ≤ (19 / 20) * V n)
    (at_four : reflectedK ((103 : ℝ≥0∞) / 200) V 4 ≤ 1 / 40) :
    Gap ((103 : ℝ≥0∞) / 200) :=
  critical_gap_of_head_and_tail head (reflected_geometric_tail _ _ _ V initial rate at_four)

#print axioms critical_gap_of_head_and_tail
#print axioms critical_gap_of_reflected

end CollatzShadowing.LogFloor
