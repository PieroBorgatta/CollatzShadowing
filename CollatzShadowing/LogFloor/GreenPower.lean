/-
Source: PROOF_EN.md §3, the power-floor bound for 1 ≤ sigma ≤ 17/16.
The row-envelope gap is an explicit hypothesis.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.CriticalBound

open scoped ENNReal

namespace CollatzShadowing.LogFloor

noncomputable def powerSplit (L : ℝ) : ℕ :=
  ⌊L + 2 * (Real.log (L + 2) / Real.log (3 / 2))⌋₊ + 1

private theorem floor_cut_le (L : ℝ) (hL : 1 ≤ L) : ⌊L⌋₊ + 1 ≤ powerSplit L := by
  unfold powerSplit
  have he : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  exact Nat.add_le_add_right (Nat.floor_mono
    (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (div_nonneg (Real.log_nonneg (by linarith)) he.le)))) 1

private theorem power_middle_count {L : ℝ} (hL : 1 ≤ L) :
    ((powerSplit L - (⌊L⌋₊ + 1) : ℕ) : ℝ) ≤ 5 * Real.log (L + 2) + 1 := by
  let W := Real.log (L + 2) / Real.log (3 / 2)
  have he : 2 / 5 < Real.log (3 / 2) := critical_log_constants.1
  have he₀ : 0 < Real.log (3 / 2) := lt_trans (by norm_num) he
  have hW : 0 ≤ W := div_nonneg (Real.log_nonneg (by linarith)) he₀.le
  have hW' : 2 * W ≤ 5 * Real.log (L + 2) := by
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 5 * Real.log (3 / 2) by linarith)
      (Real.log_nonneg (show (1 : ℝ) ≤ L + 2 by linarith))
    unfold W
    rw [← mul_div_assoc]
    exact (div_le_iff₀ he₀).mpr (by nlinarith only [hh])
  have hN := Nat.floor_le (show 0 ≤ L + 2 * W by linarith)
  have hn := Nat.lt_floor_add_one L
  rw [Nat.cast_sub (floor_cut_le L hL)]
  simp only [powerSplit, Nat.cast_add, Nat.cast_one]
  change (⌊L + 2 * W⌋₊ : ℝ) + 1 - ((⌊L⌋₊ : ℝ) + 1) ≤ _
  linarith

private theorem power_tail_real (y : ℝ) (hy : 0 ≤ y)
    (hL : 1 ≤ Real.log (y + 1) / Real.log (3 / 2)) :
    let L := Real.log (y + 1) / Real.log (3 / 2)
    let N := powerSplit L
    (2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3) ≤ (153 : ℝ) / L := by
  dsimp only
  let ell := Real.log (3 / 2)
  let L := Real.log (y + 1) / ell
  let W := Real.log (L + 2) / ell
  let N := powerSplit L
  change (2 / 3 : ℝ) ^ N * (y * (18 * (N : ℝ) + 42) + 3) ≤ 153 / L
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hL2 : 0 < L + 2 := by linarith
  have he : 2 / 5 < ell := critical_log_constants.1
  have he₀ : 0 < ell := lt_trans (by norm_num) he
  have hLy : L * ell = Real.log (y + 1) := div_mul_cancel₀ _ he₀.ne'
  have hW₀ : 0 ≤ W := div_nonneg (Real.log_nonneg (by linarith)) he₀.le
  have hW' : 2 * W ≤ 5 * (L + 1) := by
    have hl := Real.log_le_sub_one_of_pos hL2
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 5 * ell by linarith)
      (show 0 ≤ L + 1 by linarith)
    unfold W
    rw [← mul_div_assoc]
    exact (div_le_iff₀ he₀).mpr (by nlinarith only [hl, hh])
  have hN₁ : L + 2 * W < (N : ℝ) := by
    simpa [N, powerSplit, W, ell] using Nat.lt_floor_add_one (L + 2 * W)
  have hN₂ : (N : ℝ) ≤ 6 * (L + 1) := by
    have hh := Nat.floor_le (show 0 ≤ L + 2 * W by linarith)
    simp only [N, powerSplit, Nat.cast_add, Nat.cast_one]
    change (⌊L + 2 * W⌋₊ : ℝ) + 1 ≤ _
    linarith
  have hg : (2 / 3 : ℝ) ^ N ≤ ((y + 1) * (L + 2) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    have h := mul_lt_mul_of_pos_right hN₁ he₀
    rw [add_mul, hLy, mul_assoc, show W * ell = Real.log (L + 2)
      from div_mul_cancel₀ _ he₀.ne'] at h
    calc
      _ ≤ Real.exp (-(Real.log (y + 1) + 2 * Real.log (L + 2))) :=
        Real.exp_le_exp.mpr (by nlinarith only [h])
      _ = _ := by
        rw [show 2 * Real.log (L + 2) = Real.log ((L + 2) ^ 2) by rw [Real.log_pow]; norm_num]
        rw [← Real.log_mul (by positivity) (by positivity),
          Real.exp_neg, Real.exp_log (by positivity)]
  have hN₀ : (0 : ℝ) ≤ N := by positivity
  calc
    _ ≤ ((y + 1) * (L + 2) ^ 2)⁻¹ * (y * (18 * (N : ℝ) + 42) + 3) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ ≤ (18 * (N : ℝ) + 45) / ((L + 2) ^ 2) := by
      rw [← div_eq_inv_mul]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hv : y * (18 * (N : ℝ) + 42) + 3 ≤ (18 * (N : ℝ) + 45) * (y + 1) := by
        nlinarith only [hy, hN₀]
      nlinarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (L + 2) ^ 2)]
    _ ≤ 153 * (L + 1) / (L + 2) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hL₀).mpr (by nlinarith only [hL])

private theorem ofReal_finset_sum_le (s : Finset ℕ) (u : ℕ → ℝ≥0∞) (v : ℕ → ℝ)
    (huv : ∀ i ∈ s, u i ≤ ENNReal.ofReal (v i))
    (hv : ∀ i ∈ s, 0 ≤ v i) {b : ℝ} (hs : (∑ i ∈ s, v i) ≤ b) :
    (∑ i ∈ s, u i) ≤ ENNReal.ofReal b :=
  (Finset.sum_le_sum huv).trans ((ENNReal.ofReal_sum_of_nonneg hv).ge.trans
    (ENNReal.ofReal_le_ofReal hs))

/-- The uniform power-floor Green estimate in the stated exponent range. -/
theorem power_green_bound {σ : ℝ} (hσ₀ : 1 ≤ σ) (hσ₁ : σ ≤ 17 / 16)
    (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    ∃ C > 0, ∀ y, IsUnitOdd y →
      green (logFloorPower σ) y ≤ ENNReal.ofReal (C * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ)) := by
  let θ := criticalTheta
  let δ := θ + 1 - σ
  let c := (5 / 3 : ℝ) * (4 : ℝ) ^ σ
  let P := c * (1 + (2 : ℝ) ^ δ / δ)
  let M := c * (5 * (Real.log 3 + δ⁻¹) + 1)
  have hθ₀ : (1 / 16 : ℝ) < θ := critical_theta_range.1
  have hθ₁ : θ < 1 := critical_theta_range.2
  have hδ₀ : 0 < δ := by dsimp [δ]; linarith
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨(P + M + 153) * (2 : ℝ) ^ (σ - 1), by positivity, ?_⟩
  intro y hy
  let L := depthLength y
  let N := powerSplit L
  let n := ⌊L⌋₊ + 1
  let A (k : ℕ) := (discountedK^[k]) (logFloorPower σ) y
  let R := L ^ (1 - σ)
  have hL : 1 ≤ L := depthLength_one_le hy
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR : 0 < R := by dsimp [R]; positivity
  have hnN : n ≤ N := floor_cut_le L hL
  have hN : 0 < N := by unfold N powerSplit; omega
  have hhead : (∑ k ∈ Finset.range n, A k) ≤ ENNReal.ofReal (P * R) := by
    let V (k : ℕ) := c * (L ^ (-θ) * (L - (k : ℝ) + 1) ^ (θ - σ))
    have hkn (k : ℕ) (hk : k ∈ Finset.range n) : (k : ℝ) ≤ L := by
      have hh : k ≤ ⌊L⌋₊ := by have := Finset.mem_range.mp hk; dsimp [n] at this; omega
      exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hL₀.le)
    refine ofReal_finset_sum_le _ A V ?_ ?_ ?_
    · intro k hk
      simpa only [depthRemaining, if_pos (hkn k hk), V, A, L, c, θ] using
        power_depth_bound_real hσ₀ hy k hgap
    · intro k hk
      have ht : 0 < L - (k : ℝ) + 1 := by linarith [hkn k hk]
      dsimp [V]
      positivity
    · simp only [V, ← Finset.mul_sum]
      have hh := power_head_bound_real hL hθ₀ hθ₁ hσ₀ hσ₁
      rw [← Finset.mul_sum] at hh
      exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by unfold P R; ring)
  have hmid : (∑ k ∈ Finset.Ico n N, A k) ≤ ENNReal.ofReal (M * R) := by
    let V (_ : ℕ) := c * L ^ (-θ)
    refine ofReal_finset_sum_le _ A V ?_ (fun _ _ => by dsimp [V]; positivity) ?_
    · intro k hk
      have hkl : L < (k : ℝ) :=
        (Nat.lt_floor_add_one L).trans_le (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
      simpa only [depthRemaining, if_neg hkl.not_ge, Real.one_rpow, mul_one, V, A, L, c, θ] using
        power_depth_bound_real hσ₀ hy k hgap
    · have hcount := power_middle_count hL
      have hpow : L ^ (-θ) ≤ R :=
        Real.rpow_le_rpow_of_exponent_le hL (by dsimp [δ] at hδ₀; linarith)
      have hmm :
          ((N - n : ℕ) : ℝ) * L ^ (-θ) ≤ (5 * (Real.log 3 + δ⁻¹) + 1) * R := by
        calc
          _ ≤ (5 * Real.log (L + 2) + 1) * L ^ (-θ) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
          _ = 5 * (L ^ (-θ) * Real.log (L + 2)) + L ^ (-θ) := by ring
          _ ≤ 5 * ((Real.log 3 + δ⁻¹) * R) + R :=
            add_le_add (mul_le_mul_of_nonneg_left (power_middle_log_bound_real hL hδ₀)
              (by norm_num)) hpow
          _ = _ := by ring
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      dsimp [V, M]
      calc
        _ = c * (((N - n : ℕ) : ℝ) * L ^ (-θ)) := by ring
        _ ≤ _ := by
          calc
            _ ≤ c * ((5 * (Real.log 3 + δ⁻¹) + 1) * R) :=
              mul_le_mul_of_nonneg_left hmm hc.le
            _ = _ := by ring
  have htail : (∑' j : ℕ, A (N + j)) ≤ ENNReal.ofReal (153 * R) := by
    refine (discounted_green_tail_le_of_le_one (logFloorPower σ)
      (logFloorPower_le_one (zero_le_one.trans hσ₀)) N y hN hy).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (power_tail_real (y : ℝ) (by positivity) hL).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
  have hfull : green (logFloorPower σ) y =
      (∑ k ∈ Finset.range n, A k) + (∑ k ∈ Finset.Ico n N, A k) + ∑' j : ℕ, A (N + j) := by
    change (∑' k : ℕ, A k) = _
    rw [Finset.sum_range_add_sum_Ico _ hnN]
    have hs : Summable (fun j : ℕ => A (j + N)) := ENNReal.summable
    simpa only [Nat.add_comm N] using (hs.sum_add_tsum_nat_add' (f := A) (k := N)).symm
  have hlog_le_L : 1 + Real.log ((y : ℝ) + 1) ≤ 2 * L := by
    have hell : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have h : L * Real.log (3 / 2) = Real.log ((y : ℝ) + 1) := div_mul_cancel₀ _ hell.ne'
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    nlinarith only [hL, h, hlog, mul_nonneg hL₀.le (show 0 ≤ 1 - Real.log (3 / 2) by linarith)]
  have hcomp : R ≤ (2 : ℝ) ^ (σ - 1) * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ) := by
    have hpos : 0 < 1 + Real.log ((y : ℝ) + 1) := by
      have := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg y))
      linarith
    have hh := Real.rpow_le_rpow_of_nonpos hpos hlog_le_L (by linarith : 1 - σ ≤ 0)
    rw [Real.mul_rpow (by norm_num) hL₀.le] at hh
    calc
      _ = (2 : ℝ) ^ (σ - 1) * ((2 : ℝ) ^ (1 - σ) * R) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), show σ - 1 + (1 - σ) = 0 by ring]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  rw [hfull]
  refine (add_le_add (add_le_add hhead hmid) htail).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (P + M + 153) * R := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcomp (by positivity)

#print axioms power_green_bound

end CollatzShadowing.LogFloor
