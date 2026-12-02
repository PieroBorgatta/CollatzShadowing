/-
Source: PROOF_EN.md §1, formula (4).
This checks the rational comparison and the finite reflected-row arithmetic.
The transfer to the infinite operator, initial profiles and Gap is separate.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CollatzShadowing.LogFloor.GapReflectedData
import CollatzShadowing.LogFloor.Rows
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped ENNReal Topology

namespace CollatzShadowing.LogFloor

theorem critical_gap_rational_comparison :
    let z : ℚ := 103 / 200
    let r : ℚ := 19 / 20
    z + z ^ 2 + z ^ 2 * (1 - z ^ 2) * (153 / 250 + (1 / 40) / (1 - r)) =
      199386467541 / 200000000000 ∧
    (199386467541 / 200000000000 : ℚ) < 1 := by
  norm_num

private def rootScale : ℕ := 10 ^ 10

private def coeff (n : ℕ) : ℕ :=
  reflectedCoefficients.getD ((n % 81) / 3) 0

private def child (n i : ℕ) : ℕ := (2 ^ (2 * i + 1) * n + 1) / 3

private def inflatedChild (n i : ℕ) : ℕ :=
  let m := child n i
  if m % 3 = 2 then 2 * m else m

private def rootOK (n i u : ℕ) : Bool :=
  if child n i % 3 = 0 then u == 0
  else decide ((inflatedChild n i - 1) * rootScale ^ 4 ≤ u ^ 4 * (n - 1))

private def scaledTerm (n i u : ℕ) : ℕ :=
  let tick := 2 * i + (if child n i % 3 = 2 then 1 else 0)
  103 ^ tick * 200 ^ (80 - tick) * coeff (inflatedChild n i) * u

private def truncNumerator (n : ℕ) (roots : List ℕ) : ℕ :=
  (roots.zipIdx.map fun (u, i) => scaledTerm n i u).sum

private def truncDenominator (n : ℕ) : ℕ := 200 ^ 80 * coeff n * rootScale

-- Geometric remainder at ratio 309/500 from exponent 81 onward.
private def tailNumerator : ℕ := 309 ^ 81 * 200 * 500 * 1466124
private def tailDenominator : ℕ := 500 ^ 81 * 103 * (500 - 309) * 192598

private def rowNumerator (n : ℕ) (roots : List ℕ) : ℕ :=
  truncNumerator n roots * tailDenominator + tailNumerator * truncDenominator n

private def rowDenominator (n : ℕ) : ℕ := truncDenominator n * tailDenominator

private def reflectedRowOK (n : ℕ) (roots : List ℕ) : Bool :=
  roots.length == 40 &&
    roots.zipIdx.all (fun (u, i) => rootOK n i u) &&
    decide (20 * rowNumerator n roots < 19 * rowDenominator n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- The kernel evaluates all rounded roots and rational sums in the table.
/-- Exact denominators, rounded heights and rates on the 81 representatives. -/
theorem critical_reflected_rows_arithmetic :
    (reflectedCoefficients.length == 27 &&
      reflectedCoefficients.all (fun c => decide (192598 ≤ c ∧ c ≤ 1466124)) &&
      reflectedRootRows.length == 81 &&
      reflectedRootRows.zipIdx.all (fun (roots, i) => reflectedRowOK (4 + 3 * i) roots)) =
      true := by
  decide +kernel

/-- Arithmetic for the initial tail contribution at the representative four. -/
theorem critical_reflected_four_arithmetic :
    3 * rootScale ^ 4 ≤ reflectedRootThree ^ 4 ∧
      40 * coeff 4 * reflectedRootThree * rowNumerator 4 (reflectedRootRows.headD []) <
        10 ^ 7 * rootScale * rowDenominator 4 := by
  decide +kernel

/-- A nonnegative supersolution to the doubling recurrence majorizes the row. -/
theorem row_le_of_recurrence_barrier {z : ℝ≥0∞} (hz : z < 1)
    (k : ℕ) (upper : ℤ → ℝ≥0∞)
    (h : ∀ y, z * upper (2 * y) +
      (if y % 3 = 2 then row z k (invEdge 1 y) else 0) ≤ upper y) :
    ∀ y, row z (k + 1) y ≤ upper y := by
  let cap := (∑' n : ℕ, z ^ n) ^ (k + 1)
  have hc : cap ≠ ⊤ := by
    dsimp [cap]
    rw [ENNReal.tsum_geometric]
    apply ENNReal.pow_ne_top
    exact ENNReal.inv_ne_top.mpr (by simpa [tsub_eq_zero_iff_le] using hz.not_ge)
  have hiter (n : ℕ) : ∀ y, row z (k + 1) y ≤ upper y + z ^ n * cap := by
    induction n with
    | zero =>
        intro y
        simpa [cap] using (row_le_geom z (k + 1) y).trans le_add_self
    | succ n ih =>
        intro y
        let first := if y % 3 = 2 then row z k (invEdge 1 y) else 0
        rw [row_step z (by omega : 1 ≤ k + 1) y]
        change z * row z (k + 1) (2 * y) + first ≤ _
        calc
          _ ≤ z * (upper (2 * y) + z ^ n * cap) + first :=
            add_le_add (mul_le_mul_right (ih _) _) le_rfl
          _ = (z * upper (2 * y) + first) + z ^ (n + 1) * cap := by
            rw [mul_add, pow_succ', mul_assoc]
            ac_rfl
          _ ≤ _ := add_le_add (h y) le_rfl
  intro y
  have hp := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hz)
    (Or.inr hc)
  have hlim : Tendsto (fun n : ℕ => upper y + z ^ n * cap) atTop (𝓝 (upper y)) := by
    simpa using Tendsto.add tendsto_const_nhds hp
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n y)

/-- A family of grid bounds satisfying the recurrence bounds every depth. -/
theorem row_le_of_grid_bounds {z : ℝ≥0∞} (hz : z < 1)
    (upper : ℕ → ℤ → ℝ≥0∞) (base : ∀ y, 1 ≤ upper 0 y)
    (step : ∀ k y, z * upper (k + 1) (2 * y) +
      (if y % 3 = 2 then upper k (invEdge 1 y) else 0) ≤ upper (k + 1) y) :
    ∀ k y, row z k y ≤ upper k y := by
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
      apply row_le_of_recurrence_barrier hz k (upper (k + 1))
      intro y
      apply le_trans (add_le_add le_rfl ?_) (step k y)
      split_ifs
      · exact ih _
      · exact le_rfl

/-- The least representative maximizes the relative reflected height. -/
theorem reflected_height_ratio_le {a u r n : ℝ} (ha : 2 ≤ a) (hu : 1 ≤ u)
    (hr : 1 < r) (hrn : r ≤ n) :
    (u * (a * n + 1) / 3 - 1) / (n - 1) ≤
      (u * (a * r + 1) / 3 - 1) / (r - 1) := by
  have hn : 1 < n := hr.trans_le hrn
  have hcoef : 0 ≤ u * (a + 1) / 3 - 1 := by
    have hh := mul_le_mul hu (show (3 : ℝ) ≤ a + 1 by linarith)
      (by norm_num) (by linarith)
    linarith
  have heq (x : ℝ) (hx : 1 < x) :
      (u * (a * x + 1) / 3 - 1) / (x - 1) =
        u * a / 3 + (u * (a + 1) / 3 - 1) / (x - 1) := by
    field_simp [show x - 1 ≠ 0 by linarith]
    <;> ring
  rw [heq n hn, heq r hr]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hcoef (by linarith) (by linarith))

#print axioms reflected_height_ratio_le
#print axioms row_le_of_grid_bounds
#print axioms row_le_of_recurrence_barrier
#print axioms critical_reflected_rows_arithmetic
#print axioms critical_reflected_four_arithmetic
#print axioms critical_gap_rational_comparison

end CollatzShadowing.LogFloor
