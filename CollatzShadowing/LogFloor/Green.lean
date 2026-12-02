/-
Source: PROOF_EN.md §3, formula (7) and its first-step identity.
The nonnegative series satisfies the first-step identity. The logarithmic
bound for an exponent-one run and geometric interpolation are also checked.
The full path bounds and Green convergence require further estimates.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Operator
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

open scoped ENNReal

namespace CollatzShadowing.LogFloor

noncomputable def discountedK (f : ℕ → ℝ≥0∞) (y : ℕ) : ℝ≥0∞ :=
  (2 / 3 : ℝ≥0∞) * K f y

noncomputable def green (f : ℕ → ℝ≥0∞) (y : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (discountedK^[k]) f y

theorem K_tsum {ι : Type*} (f : ι → ℕ → ℝ≥0∞) (y : ℕ) :
    K (fun x => ∑' i, f i x) y = ∑' i, K (f i) y := by
  have h (e : ℕ) : KTerm (fun x => ∑' i, f i x) e y = ∑' i, KTerm (f i) e y := by
    unfold KTerm
    split_ifs
    · rw [ENNReal.tsum_mul_left]
    · simp
  unfold K
  exact (tsum_congr h).trans ENNReal.tsum_comm

theorem green_first_step (f : ℕ → ℝ≥0∞) (y : ℕ) :
    green f y = f y + discountedK (green f) y := by
  unfold green
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply', discountedK, K_tsum,
    ENNReal.tsum_mul_left]

theorem le_green (f : ℕ → ℝ≥0∞) (y : ℕ) : f y ≤ green f y := by
  rw [green_first_step]
  exact le_add_right le_rfl

theorem K_green (f : ℕ → ℝ≥0∞) (y : ℕ) (hf : f y ≠ ⊤) :
    K (green f) y = (3 / 2 : ℝ≥0∞) * (green f y - f y) := by
  have hc : (3 / 2 : ℝ≥0∞) * (2 / 3) = 1 := by
    simp only [div_eq_mul_inv]
    calc
      (3 : ℝ≥0∞) * 2⁻¹ * (2 * 3⁻¹) = (2⁻¹ * 2) * (3 * 3⁻¹) := by ac_rfl
      _ = 1 := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by simp),
          ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  conv_rhs => rw [green_first_step]
  rw [ENNReal.add_sub_cancel_left hf, discountedK, ← mul_assoc, hc, one_mul]

theorem green_superharmonic (f : ℕ → ℝ≥0∞) (y : ℕ) (hf : f y ≠ ⊤) :
    K (green f) y ≤ (3 / 2 : ℝ≥0∞) * green f y := by
  rw [K_green f y hf]
  exact mul_le_mul_right tsub_le_self _

/-- The shifted height identity along a run of exponent-one steps. -/
theorem exponent_one_run (x : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 2 * (x (i + 1) + 1) = 3 * (x i + 1)) :
    2 ^ n * (x n + 1) = 3 ^ n * (x 0 + 1) := by
  induction n with
  | zero => simp
  | succ n shorter =>
    have prefix_identity := shorter (fun i hi => step i (by omega))
    have last_identity := step n (by omega)
    calc
      2 ^ (n + 1) * (x (n + 1) + 1) = 2 ^ n * (2 * (x (n + 1) + 1)) := by
        rw [pow_succ]
        ring
      _ = 3 * (2 ^ n * (x n + 1)) := by rw [last_identity]; ring
      _ = 3 ^ (n + 1) * (x 0 + 1) := by rw [prefix_identity, pow_succ]; ring

/-- A run of n exponent-one steps requires n binary digits at the shifted start. -/
theorem exponent_one_run_dvd (x : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 2 * (x (i + 1) + 1) = 3 * (x i + 1)) :
    2 ^ n ∣ x 0 + 1 := by
  have hc : Nat.Coprime (2 ^ n) (3 ^ n) := (by decide : Nat.Coprime 2 3).pow _ _
  apply hc.dvd_of_dvd_mul_left
  exact ⟨x n + 1, (exponent_one_run x n step).symm⟩


/-- A whole exponent-one run increases the logarithmic height by at most log₂ 3. -/
theorem exponent_one_run_log (x : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 2 * (x (i + 1) + 1) = 3 * (x i + 1)) :
    Real.log ((x n : ℝ) + 1) ≤
      (Real.log 3 / Real.log 2) * Real.log ((x 0 : ℝ) + 1) := by
  have ha := exponent_one_run x n step
  have hd := exponent_one_run_dvd x n step
  have hpow_nat : 2 ^ n ≤ x 0 + 1 := Nat.le_of_dvd (by omega) hd
  have hpow : (2 : ℝ) ^ n ≤ (x 0 : ℝ) + 1 := by exact_mod_cast hpow_nat
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ n) hpow
  rw [Real.log_pow] at hl
  have hcast : 2 ^ n * ((x n : ℝ) + 1) = 3 ^ n * ((x 0 : ℝ) + 1) := by
    exact_mod_cast ha
  have he := congrArg Real.log hcast
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at he
  have heq : Real.log ((x n : ℝ) + 1) =
      Real.log ((x 0 : ℝ) + 1) + n * (Real.log 3 - Real.log 2) := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₂₃ : 0 ≤ Real.log 3 - Real.log 2 :=
    sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h₂).mpr
  calc
    _ = Real.log ((x 0 : ℝ) + 1) * Real.log 2 +
        (n * Real.log 2) * (Real.log 3 - Real.log 2) := by rw [heq]; ring
    _ ≤ Real.log ((x 0 : ℝ) + 1) * Real.log 2 +
        Real.log ((x 0 : ℝ) + 1) * (Real.log 3 - Real.log 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hl h₂₃)
    _ = _ := by ring

/-- The minimum of two positive bounds is at most their weighted geometric mean. -/
theorem min_le_geometric_interpolation {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (htheta : 0 ≤ θ) (htheta_one : θ ≤ 1) :
    min a b ≤ a ^ θ * b ^ (1 - θ) := by
  have hm : 0 < min a b := lt_min ha hb
  have hsum : θ + (1 - θ) = 1 := by ring
  calc
    min a b = (min a b) ^ (θ + (1 - θ)) := by rw [hsum, Real.rpow_one]
    _ = (min a b) ^ θ * (min a b) ^ (1 - θ) := Real.rpow_add hm _ _
    _ ≤ a ^ θ * b ^ (1 - θ) :=
      mul_le_mul
        (Real.rpow_le_rpow hm.le (min_le_left _ _) htheta)
        (Real.rpow_le_rpow hm.le (min_le_right _ _) (sub_nonneg.mpr htheta_one))
        (Real.rpow_nonneg hm.le _)
        (Real.rpow_nonneg ha.le _)

/-- The tilt pays two competing source-height bounds, for any positive power floor. -/
theorem power_tilted_min_le {u L t σ θ : ℝ}
    (hu : 0 < u) (hL : 0 < L) (ht : 0 < t) (hsigma : 0 < σ)
    (htheta : 0 ≤ θ) (htheta_sigma : θ ≤ σ) :
    min ((u / L) ^ σ) ((1 / t) ^ σ) / u ^ θ ≤
      1 / (L ^ θ * t ^ (σ - θ)) := by
  have ha : 0 < u / L := div_pos hu hL
  have hb : 0 < 1 / t := div_pos one_pos ht
  have hsplit :=
    min_le_geometric_interpolation (Real.rpow_pos_of_pos ha σ)
      (Real.rpow_pos_of_pos hb σ) (div_nonneg htheta hsigma.le)
      ((div_le_one hsigma).2 htheta_sigma)
  have hleft : σ * (θ / σ) = θ := by field_simp
  have hright : σ * (1 - θ / σ) = σ - θ := by
    rw [mul_sub, mul_one, hleft]
  rw [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, hleft, hright] at hsplit
  refine (div_le_div_of_nonneg_right hsplit (Real.rpow_nonneg hu.le _)).trans_eq ?_
  rw [Real.div_rpow hu.le hL.le, Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) ht.le,
    Real.one_rpow]
  field_simp [(Real.rpow_pos_of_pos hu θ).ne', (Real.rpow_pos_of_pos hL θ).ne',
    (Real.rpow_pos_of_pos ht (σ - θ)).ne']

noncomputable def logGain : ℝ := Real.log 3 / Real.log 2

noncomputable def criticalTheta : ℝ := Real.log (103 / 100) / Real.log logGain

private theorem logGain_gt : (3 / 2 : ℝ) < logGain := by
  have ht := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ 3)
    (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  rw [Real.log_pow, Real.log_pow] at ht
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  push_cast at ht
  linarith

private theorem logGain_lt : logGain < (8 / 5 : ℝ) := by
  have ht := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ 5)
    (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.log_pow, Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  push_cast at ht
  linarith

theorem critical_log_constants :
    (2 / 5 : ℝ) < Real.log (3 / 2) ∧ (163 / 60 : ℝ) < Real.exp 1 ∧ Real.log 3 < 11 / 10 := by
  have ha := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 2
  have hb := Real.log_div_le_sum_range_add (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at ha hb
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · exact lt_trans (by norm_num) Real.exp_one_gt_d9
  · linarith

theorem critical_theta_range : (1 / 16 : ℝ) < criticalTheta ∧ criticalTheta < 1 := by
  have hg : 1 < logGain := (by norm_num : (1 : ℝ) < 3 / 2).trans logGain_gt
  have hglog := Real.log_pos hg
  constructor
  · have hh := Real.log_lt_log (lt_trans zero_lt_one hg)
        (logGain_lt.trans (by norm_num : (8 / 5 : ℝ) < (103 / 100 : ℝ) ^ 16))
    rw [Real.log_pow] at hh
    apply (lt_div_iff₀ hglog).mpr
    push_cast at hh
    linarith
  · apply (div_lt_iff₀ hglog).mpr
    simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 103 / 100)
      ((by norm_num : (103 / 100 : ℝ) < 3 / 2).trans logGain_gt)

/-- A forward affine path, with e i the ticks beyond the first division. -/
theorem affine_path_log_gain (x e : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 3 * x i + 1 = 2 ^ (e i + 1) * x (i + 1)) :
    Real.log ((x n : ℝ) + 1) ≤ logGain ^ ((∑ i ∈ Finset.range n, e i) + 1) *
      Real.log ((x 0 : ℝ) + 1) := by
  have hg₁ : 1 ≤ logGain := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans logGain_gt.le
  have hg₀ : 0 ≤ logGain := zero_le_one.trans hg₁
  induction n using Nat.strong_induction_on generalizing x e with
  | h n ih =>
      by_cases existsExtra : ∃ i : ℕ, i < n ∧ 0 < e i
      · let j := Nat.find existsExtra
        have hj : j < n ∧ 0 < e j := Nat.find_spec existsExtra
        let m := n - (j + 1)
        have hm : j + 1 + m = n := by dsimp [m]; omega
        have hmn : m < n := by dsimp [m]; omega
        have hprefix : ∀ i < j, 2 * (x (i + 1) + 1) = 3 * (x i + 1) := by
          intro i hi
          have he : e i = 0 := by
            by_contra hn
            exact (Nat.find_min existsExtra hi) ⟨lt_trans hi hj.1, by omega⟩
          have hh := step i (lt_trans hi hj.1)
          rw [he, zero_add, pow_one] at hh
          omega
        have hjstep : x (j + 1) ≤ x j := by
          have hpow : 4 ≤ (2 : ℕ) ^ (e j + 1) := by
            exact pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega : 2 ≤ e j + 1)
          have hh := Nat.mul_le_mul_right (x (j + 1)) hpow
          rw [← step j hj.1] at hh
          omega
        have hlogstep : Real.log ((x (j + 1) : ℝ) + 1) ≤ Real.log ((x j : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hjstep 1)
        have hb := ih m hmn (fun i => x (j + 1 + i)) (fun i => e (j + 1 + i)) (by
          intro i hi
          have hh := step (j + 1 + i) (by omega)
          simpa only [Nat.add_assoc] using hh)
        simp only [hm, Nat.add_zero] at hb
        let E := ∑ i ∈ Finset.range m, e (j + 1 + i)
        have hE : E + 2 ≤ (∑ i ∈ Finset.range n, e i) + 1 := by
          rw [← hm, Finset.sum_range_add, Finset.sum_range_succ]
          dsimp [E]
          omega
        calc
          _ ≤ logGain ^ (E + 1) * Real.log ((x (j + 1) : ℝ) + 1) := hb
          _ ≤ logGain ^ (E + 1) * (logGain * Real.log ((x 0 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left
              (hlogstep.trans (exponent_one_run_log x j hprefix)) (by positivity)
          _ = logGain ^ (E + 2) * Real.log ((x 0 : ℝ) + 1) := by
            rw [pow_succ logGain (E + 1), mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg₁ hE)
            (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (x 0))))
      · have hall : ∀ i < n, e i = 0 := by
          intro i hi
          by_contra hne
          exact existsExtra ⟨i, hi, by omega⟩
        have hsum : ∑ i ∈ Finset.range n, e i = 0 := by
          exact Finset.sum_eq_zero fun i hi => hall i (Finset.mem_range.mp hi)
        have hstep : ∀ i < n, 2 * (x (i + 1) + 1) = 3 * (x i + 1) := by
          intro i hi
          have h := step i hi
          rw [hall i hi, zero_add, pow_one] at h
          omega
        rw [hsum, zero_add, pow_one]
        exact exponent_one_run_log x n hstep

theorem affine_path_shifted_height (x e : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, 3 * x i + 1 = 2 ^ (e i + 1) * x (i + 1)) :
    (x n : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ n * ((x 0 : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn := step n (by omega)
      have hd : 2 ≤ (2 : ℕ) ^ (e n + 1) := by
        simpa only [pow_one] using
          pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by omega : 1 ≤ e n + 1)
      have hh := Nat.mul_le_mul_right (x (n + 1)) hd
      rw [← hn] at hh
      have hh' : 2 * (x (n + 1) + 1) ≤ 3 * (x n + 1) := by omega
      have hreal : (2 : ℝ) * ((x (n + 1) : ℝ) + 1) ≤ 3 * ((x n : ℝ) + 1) := by
        exact_mod_cast hh'
      calc
        _ ≤ (3 / 2 : ℝ) * ((x n : ℝ) + 1) := by linarith
        _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ n * ((x 0 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (ih fun i hi => step i (by omega)) (by norm_num)
        _ = _ := by rw [pow_succ']; ring

/-- Two visits to one target spend different numbers of extra division ticks. -/
theorem repeated_hit_has_extra (x e : ℕ → ℕ) {n m : ℕ} (hnm : n < m)
    (step : ∀ i < m, 3 * x i + 1 = 2 ^ (e i + 1) * x (i + 1)) (hxy : x n = x m) :
    (∑ i ∈ Finset.range n, e i) < ∑ i ∈ Finset.range m, e i := by
  let d := m - n
  have hd : 0 < d := by dsimp [d]; omega
  have hnd : n + d = m := by dsimp [d]; omega
  have hsum : 0 < ∑ i ∈ Finset.range d, e (n + i) := by
    by_contra hn
    have hz : (∑ i ∈ Finset.range d, e (n + i)) = 0 := by omega
    have hrun : ∀ i < d, 2 * (x (n + (i + 1)) + 1) = 3 * (x (n + i) + 1) := by
      intro i hi
      have hb : e (n + i) ≤ ∑ j ∈ Finset.range d, e (n + j) :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (e (n + j))) (Finset.mem_range.mpr hi)
      have hzero : e (n + i) = 0 := by rw [hz] at hb; omega
      have hh := step (n + i) (by omega)
      rw [hzero, zero_add, pow_one, Nat.add_assoc] at hh
      omega
    have h := exponent_one_run (fun i => x (n + i)) d hrun
    simp only [hnd, Nat.add_zero, ← hxy] at h
    have hlt : 2 ^ d * (x n + 1) < 3 ^ d * (x n + 1) :=
      Nat.mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ (by decide : (2 : ℕ) < 3) (by decide) hd.ne') (by omega)
    exact hlt.ne h
  rw [← hnd, Finset.sum_range_add]
  exact Nat.lt_add_of_pos_right hsum

/-- A fixed source has vanishing total discounted weight at high targets. -/
theorem fixed_source_return_mass (x e : ℕ → ℕ) (y B : ℕ)
    (step : ∀ i, 3 * x i + 1 = 2 ^ (e i + 1) * x (i + 1))
    (hlarge : logGain ^ (B + 1) * Real.log ((x 0 : ℝ) + 1) < Real.log ((y : ℝ) + 1)) :
    (∑' k : ℕ, if x k = y then ((2 : ℝ≥0∞)⁻¹) ^ (∑ i ∈ Finset.range k, e i) else 0) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ B := by
  let E (k : ℕ) := ∑ i ∈ Finset.range k, e i
  let s : Set ℕ := {k | x k = y}
  let f (i : s) := E i.1 - (B + 1)
  have hg : 1 ≤ logGain := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans logGain_gt.le
  have hmin (i : s) : B + 1 ≤ E i.1 := by
    by_contra hn
    have hb : E i.1 ≤ B := by omega
    have hlog := affine_path_log_gain x e i.1 (fun k _ => step k)
    rw [show x i.1 = y from i.2] at hlog
    have hr : logGain ^ (E i.1 + 1) * Real.log ((x 0 : ℝ) + 1) ≤
        logGain ^ (B + 1) * Real.log ((x 0 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (Nat.add_le_add_right hb _))
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (x 0))))
    exact (hlog.trans hr).not_gt hlarge
  have hinj : Function.Injective f := by
    intro i j hh
    have he : E i.1 = E j.1 := by
      change E i.1 - (B + 1) = E j.1 - (B + 1) at hh
      have hi := hmin i
      have hj := hmin j
      omega
    apply Subtype.ext
    apply le_antisymm
    · by_contra hn
      exact (repeated_hit_has_extra x e (lt_of_not_ge hn) (fun k _ => step k)
        (j.2.trans i.2.symm)).ne he.symm
    · by_contra hn
      exact (repeated_hit_has_extra x e (lt_of_not_ge hn) (fun k _ => step k)
        (i.2.trans j.2.symm)).ne he
  have heq : (∑' i : s, ((2 : ℝ≥0∞)⁻¹) ^ E i.1) =
      ∑' k : ℕ, if x k = y then ((2 : ℝ≥0∞)⁻¹) ^ E k else 0 := by
    calc
      _ = ∑' k : ℕ, s.indicator (fun j => ((2 : ℝ≥0∞)⁻¹) ^ E j) k :=
        tsum_subtype s (fun j => ((2 : ℝ≥0∞)⁻¹) ^ E j)
      _ = _ := by
        apply tsum_congr
        intro k
        simp [Set.indicator, s]
  rw [← heq]
  calc
    _ = ∑' i : s, ((2 : ℝ≥0∞)⁻¹) ^ (B + 1 + f i) := by
      apply tsum_congr
      intro i
      congr 1
      have hi := hmin i
      change E i.1 = B + 1 + (E i.1 - (B + 1))
      omega
    _ ≤ ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (B + 1 + j) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj _
    _ = _ := by
      simp only [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_one]
      rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

/-- Formula (8) for every path of affine Syracuse edges at the critical tilt. -/
theorem critical_path_floor (x e : ℕ → ℕ) (n : ℕ) (hy : 0 < x n)
    (step : ∀ i < n, 3 * x i + 1 = 2 ^ (e i + 1) * x (i + 1))
    {σ : ℝ} (hσ : 1 ≤ σ) :
    let E := ∑ i ∈ Finset.range n, e i
    let L := Real.log ((x n : ℝ) + 1) / Real.log (3 / 2)
    let t := if (n : ℝ) ≤ L then L - n + 1 else 1
    ((1 + Real.log ((x 0 : ℝ) + 1))⁻¹) ^ σ / (103 / 100 : ℝ) ^ E ≤
      (4 : ℝ) ^ σ / (L ^ criticalTheta * t ^ (σ - criticalTheta)) := by
  dsimp only
  let E := ∑ i ∈ Finset.range n, e i
  let L := Real.log ((x n : ℝ) + 1) / Real.log (3 / 2)
  let t := if (n : ℝ) ≤ L then L - n + 1 else 1
  let X := Real.log ((x 0 : ℝ) + 1)
  let ell := Real.log (3 / 2)
  change ((1 + X)⁻¹) ^ σ / (103 / 100 : ℝ) ^ E ≤
    (4 : ℝ) ^ σ / (L ^ criticalTheta * t ^ (σ - criticalTheta))
  have hg : 0 < logGain := (by norm_num : (0 : ℝ) < 3 / 2).trans logGain_gt
  have he : (2 / 5 : ℝ) < ell := critical_log_constants.1
  have he₀ : 0 < ell := lt_trans (by norm_num) he
  have he₁ : ell ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    change Real.log (3 / 2) ≤ 1
    linarith
  have hL : 0 < L := by
    have hh : (1 : ℝ) < (x n : ℝ) + 1 := by exact_mod_cast (show 1 < x n + 1 by omega)
    exact div_pos (Real.log_pos hh) he₀
  have hX : 0 ≤ X := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (x 0)))
  have ht : 0 < t := by dsimp [t]; split_ifs <;> linarith
  have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ
  have hθ : 0 ≤ criticalTheta :=
    (lt_trans (by norm_num) critical_theta_range.1).le
  have hθσ : criticalTheta ≤ σ := critical_theta_range.2.le.trans hσ
  have hgain : logGain ≤ 4 * ell := by linarith [logGain_lt]
  have hsmall : (1 + X)⁻¹ ≤ 4 * (logGain ^ E / L) := by
    rw [← one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ (by linarith : 0 < 1 + X) hL).mpr
    rw [one_mul]
    change Real.log ((x n : ℝ) + 1) / ell ≤ _
    apply (div_le_iff₀ he₀).mpr
    have hh := affine_path_log_gain x e n step
    change Real.log ((x n : ℝ) + 1) ≤ logGain ^ (E + 1) * X at hh
    rw [pow_succ] at hh
    refine hh.trans ?_
    have hj : logGain * X ≤ (4 * ell) * (1 + X) :=
      (mul_le_mul_of_nonneg_right hgain hX).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc
      _ = logGain ^ E * (logGain * X) := by ring
      _ ≤ logGain ^ E * ((4 * ell) * (1 + X)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  have hlarge : (1 + X)⁻¹ ≤ 4 * (1 / t) := by
    rw [← one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith : 0 < 1 + X) ht).mpr
    rw [one_mul]
    dsimp [t]
    split_ifs with h
    · have hlog := Real.log_le_log (by positivity) (affine_path_shifted_height x e n step)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      change Real.log ((x n : ℝ) + 1) ≤ (n : ℝ) * ell + X at hlog
      have h₁ : L - n ≤ X / ell := by
        apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ he₀).mpr
        rw [add_mul, div_mul_cancel₀ _ he₀.ne']
        linarith
      have h₂ : X / ell ≤ 4 * X := by
        apply (div_le_iff₀ he₀).mpr
        have h₀ : 1 ≤ 4 * ell := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right h₀ hX]
      linarith
    · linarith
  have hfst := Real.rpow_le_rpow (by positivity : 0 ≤ (1 + X)⁻¹) hsmall hσ₀.le
  have hsnd := Real.rpow_le_rpow (by positivity : 0 ≤ (1 + X)⁻¹) hlarge hσ₀.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hfst hsnd
  have hb : ((1 + X)⁻¹) ^ σ ≤ (4 : ℝ) ^ σ *
      min ((logGain ^ E / L) ^ σ) ((1 / t) ^ σ) := by
    rcases le_total ((logGain ^ E / L) ^ σ) ((1 / t) ^ σ) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hglog : 0 < Real.log logGain := Real.log_pos
    ((by norm_num : (1 : ℝ) < 3 / 2).trans logGain_gt)
  have hfactor : (logGain ^ E) ^ criticalTheta = (103 / 100 : ℝ) ^ E := by
    rw [← Real.rpow_pow_comm hg.le, Real.rpow_def_of_pos hg, criticalTheta]
    rw [show Real.log logGain * (Real.log (103 / 100) / Real.log logGain) =
        Real.log (103 / 100) by field_simp, Real.exp_log (by norm_num)]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [mul_div_assoc, ← hfactor]
  have hi := power_tilted_min_le (u := logGain ^ E) (by positivity) hL ht hσ₀ hθ hθσ
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (4 : ℝ) ^ σ)).trans_eq (by ring)

/-- The power sum used for the early part of the Green series. -/
theorem critical_head_power_sum (n : ℕ) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ (θ - 1)) ≤
      1 + (((n : ℝ) + 1) ^ θ - 1) / θ := by
  have ha : AntitoneOn (fun x : ℝ => x ^ (θ - 1)) (Set.Icc (1 : ℝ) (1 + n)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy (by linarith)
  have hi := AntitoneOn.sum_le_integral (x₀ := (1 : ℝ)) (a := n) ha
  have hθ : -1 < θ - 1 := by linarith
  rw [integral_rpow (Or.inl hθ), sub_add_cancel, Real.one_rpow] at hi
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have hi' :
      (∑ i ∈ Finset.range n, ((↑(i + 1) : ℝ) + 1) ^ (θ - 1)) ≤
        (((n : ℝ) + 1) ^ θ - 1) / θ := by
    simpa only [add_comm (1 : ℝ)] using hi
  linarith only [hi']

/-- The logarithmic factor in the middle part of the Green series. -/
theorem critical_middle_log {L θ : ℝ} (hL : 1 ≤ L) (hθ : 1 / 16 < θ) :
    L ^ (-θ) * Real.log (L + 2) < 7 := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hθ₀ : 0 < θ := lt_trans (by norm_num) hθ
  have hpow : L ^ (-θ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show -θ ≤ 0 by linarith)
  have hlog := Real.log_le_log (by linarith : 0 < L + 2) (by linarith : L + 2 ≤ 3 * L)
  rw [Real.log_mul (by norm_num) hL₀.ne'] at hlog
  have hbase := Real.mul_exp_neg_le_exp_neg_one (θ * Real.log L)
  have hx : L ^ (-θ) * Real.log L ≤ (Real.exp 1 * θ)⁻¹ := by
    rw [Real.rpow_def_of_pos hL₀, show Real.log L * -θ = -(θ * Real.log L) by ring]
    calc
      _ = ((θ * Real.log L) * Real.exp (-(θ * Real.log L))) / θ := by
        field_simp
      _ ≤ Real.exp (-1) / θ := div_le_div_of_nonneg_right hbase hθ₀.le
      _ = _ := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos 1).ne', hθ₀.ne']
  have heθ : (163 / 960 : ℝ) < Real.exp 1 * θ := by
    calc
      _ = (163 / 60 : ℝ) * (1 / 16) := by norm_num
      _ < Real.exp 1 * (1 / 16) := mul_lt_mul_of_pos_right critical_log_constants.2.1 (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left hθ (Real.exp_pos _)
  have hinv := inv_lt_inv₀ (lt_trans (by norm_num) heθ)
    (by norm_num : (0 : ℝ) < 163 / 960)
  have hconst : (Real.exp 1 * θ)⁻¹ < (960 / 163 : ℝ) := by
    have hh := hinv.mpr heθ
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ L ^ (-θ) * (Real.log 3 + Real.log L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = L ^ (-θ) * Real.log 3 + L ^ (-θ) * Real.log L := mul_add ..
    _ ≤ Real.log 3 + (Real.exp 1 * θ)⁻¹ := by
      exact add_le_add
        (by simpa using mul_le_mul_of_nonneg_right hpow (Real.log_nonneg (by norm_num))) hx
    _ < 7 := by linarith [critical_log_constants.2.2]

/-- The two geometric sums in the tail of the Green series. -/
theorem discounted_affine_tail_hasSum (N : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ => (2 / 3 : ℝ) ^ (N + j) * ((6 * (↑(N + j) : ℝ) + 2) * y + 1))
      ((2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3)) := by
  let r : ℝ := 2 / 3
  have h₁ := (hasSum_geometric_of_lt_one (r := r) (by norm_num [r]) (by norm_num [r])).mul_left
    ((6 * (N : ℝ) + 2) * y + 1)
  have h₂ := (hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by norm_num [r])).mul_left (6 * y)
  have h := (h₁.add h₂).mul_left (r ^ N)
  convert h using 1
  · funext j
    rw [pow_add]
    push_cast
    dsimp [r]
    ring
  · norm_num [r]
    ring

theorem discounted_affine_tail (N : ℕ) (y : ℝ) :
    (∑' j : ℕ, (2 / 3 : ℝ) ^ (N + j) * ((6 * (↑(N + j) : ℝ) + 2) * y + 1)) =
      (2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3) :=
  (discounted_affine_tail_hasSum N y).tsum_eq

theorem critical_Green_cap_arithmetic : (20 / 3 : ℝ) * (18 + 37 / 2) + 63 < 307 :=
  by norm_num

#print axioms critical_head_power_sum
#print axioms critical_middle_log
#print axioms discounted_affine_tail
#print axioms critical_Green_cap_arithmetic
#print axioms affine_path_log_gain
#print axioms affine_path_shifted_height
#print axioms critical_theta_range
#print axioms repeated_hit_has_extra
#print axioms fixed_source_return_mass
#print axioms critical_path_floor
#print axioms exponent_one_run_log
#print axioms power_tilted_min_le
#print axioms K_tsum
#print axioms green_first_step
#print axioms le_green
#print axioms K_green
#print axioms green_superharmonic

end CollatzShadowing.LogFloor
