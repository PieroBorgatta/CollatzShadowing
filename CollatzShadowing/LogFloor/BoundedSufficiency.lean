/-
Source: PROOF_EN.md §3, transferring the bounded critical Green weight
to each positive nonincreasing floor of logarithmic order.
Conditional on the gap at the critical tilt.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.CriticalBound
import Mathlib.Analysis.Asymptotics.Defs

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

theorem floor_le_multiple {ψ : ℝ → ℝ}
    (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hO : ψ =O[atTop] (fun t : ℝ => 1 / t)) :
    ∃ M > 0, ∀ t ≥ Real.log 2, ψ t ≤ M * (1 + t)⁻¹ := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  let T' := max T (max 1 (Real.log 2))
  have hT'₁ : 1 ≤ T' := (le_max_left ..).trans (le_max_right ..)
  let M := 1 + max (2 * |C|) ((1 + T') * ψ (Real.log 2))
  have hM : 0 < M := by
    have hh : 0 ≤ 2 * |C| := by positivity
    have hn := hh.trans (le_max_left (2 * |C|) ((1 + T') * ψ (Real.log 2)))
    dsimp [M]
    linarith
  refine ⟨M, hM, ?_⟩
  intro t ht
  have htpos : 0 < t := (Real.log_pos (by norm_num)).trans_le ht
  have hpos := hψ t ht
  have hbound : (1 + t) * ψ t ≤ M := by
    by_cases hlarge : T' ≤ t
    · have hnorm := hT t ((le_max_left ..).trans hlarge)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos,
        abs_of_nonneg (one_div_nonneg.mpr htpos.le)] at hnorm
      have hmul : ψ t * t ≤ |C| := by
        apply (le_div_iff₀ htpos).mp
        rw [div_eq_mul_one_div]
        exact hnorm.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have ht₁ := hT'₁.trans hlarge
      calc
        _ ≤ (2 * t) * ψ t := mul_le_mul_of_nonneg_right (by linarith) hpos
        _ = 2 * (ψ t * t) := by ring
        _ ≤ 2 * |C| := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ M := (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)
    · have hsmall : t ≤ T' := (lt_of_not_ge hlarge).le
      calc
        _ ≤ (1 + T') * ψ (Real.log 2) :=
          mul_le_mul (by linarith) (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht) hpos (by linarith)
        _ ≤ M := (le_max_right ..).trans (le_add_of_nonneg_left zero_le_one)
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by linarith : 0 < 1 + t)).mpr (by simpa [mul_comm] using hbound)

theorem K_congr_on_units {f g : ℕ → ℝ≥0∞}
    (he : ∀ x, IsUnitOdd x → f x = g x) (y : ℕ) : K f y = K g y := by
  unfold K
  apply tsum_congr
  intro e
  unfold KTerm
  split_ifs with ha
  · rw [he _ ha.2]
  · rfl

theorem critical_log_floor_bounded_sufficient
    (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hO : ψ =O[atTop] (fun t : ℝ => 1 / t)) :
    ∃ h : ℕ → ℝ≥0∞, ∃ B : ℝ,
      (∀ x, h x ≠ ⊤) ∧
      (∀ x, IsUnitOdd x → 0 < h x) ∧
      (∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y) ∧
      (∀ x, IsUnitOdd x → ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal) ∧
      (∀ y, IsUnitOdd y → (h y).toReal ≤ B) := by
  obtain ⟨M, hM, hdom⟩ := floor_le_multiple hψ hanti hO
  let C := ENNReal.ofReal M
  let g := green (logFloorPower 1)
  let h (x : ℕ) := if IsUnitOdd x then C * g x else 0
  have hEq (x : ℕ) (hx : IsUnitOdd x) : h x = C * g x := if_pos hx
  have hfinite (x : ℕ) (hx : IsUnitOdd x) : g x ≠ ⊤ :=
    (lt_of_lt_of_le (critical_green_lt_307 x hx hgap) le_top).ne
  have hf₁ (x : ℕ) : (logFloorPower 1 x).toReal = (1 + Real.log ((x : ℝ) + 1))⁻¹ := by
    have hl := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg x))
    rw [logFloorPower, Real.rpow_one, ENNReal.toReal_ofReal (by positivity)]
  have hg (x : ℕ) (hx : IsUnitOdd x) :
      (1 + Real.log ((x : ℝ) + 1))⁻¹ ≤ (g x).toReal := by
    rw [← hf₁]
    exact ENNReal.toReal_mono (hfinite x hx) (le_green (logFloorPower 1) x)
  refine ⟨h, 307 * M, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : IsUnitOdd x
    · rw [hEq x hx]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite x hx)
    · simp [h, hx]
  · intro x hx
    have hl := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg x))
    have hpos : 0 < logFloorPower 1 x := by
      rw [logFloorPower, Real.rpow_one]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    rw [hEq x hx]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hM).ne'
      (hpos.trans_le (le_green (logFloorPower 1) x)).ne'
  · intro y hy
    rw [K_congr_on_units hEq, K_const_mul, hEq y hy, mul_left_comm (3 / 2 : ℝ≥0∞)]
    exact mul_le_mul_right (green_superharmonic _ _ ENNReal.ofReal_ne_top) _
  · intro x hx
    have hp : Real.log 2 ≤ Real.log ((x : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have hh := hx.1
      exact_mod_cast (show 2 ≤ x + 1 by omega)
    rw [hEq x hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le]
    exact (hdom _ hp).trans (mul_le_mul_of_nonneg_left (hg x hx) hM.le)
  · intro y hy
    rw [hEq y hy, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM.le, mul_comm 307]
    have hbound := ENNReal.toReal_mono (by simp : (307 : ℝ≥0∞) ≠ ⊤)
      (critical_green_lt_307 y hy hgap).le
    exact mul_le_mul_of_nonneg_left (by simpa using hbound) hM.le

#print axioms critical_log_floor_bounded_sufficient

end CollatzShadowing.LogFloor
