/-
Source: PROOF_EN.md, the parts of the Statement not covered by CertifiedGap.lean:
the unconditional critical weight (`h < 307`) and power weights, the sufficiency
on an arbitrary sub-domain `D`, and the matching lower order along targets (§4, end).
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.CertifiedGap

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

/-! ### Unconditional forms -/

/-- The critical floor `f₁` has a global weight with `0 < f₁ ≤ h < 307`, `K h = q (h - f₁)`. -/
theorem critical_weight (y : ℕ) (hy : IsUnitOdd y) :
    0 < logFloorPower 1 y ∧ logFloorPower 1 y ≤ green (logFloorPower 1) y ∧
      green (logFloorPower 1) y < 307 ∧
      K (green (logFloorPower 1)) y =
        (3 / 2 : ℝ≥0∞) * (green (logFloorPower 1) y - logFloorPower 1 y) := by
  refine ⟨?_, le_green _ _, critical_green_lt_307 y hy critical_gap,
    K_green _ _ ENNReal.ofReal_ne_top⟩
  have hn := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg y))
  unfold logFloorPower
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

/-- The power-floor weights for `1 ≤ σ ≤ 17/16`, with the certificate proved. -/
theorem critical_power_weight {σ : ℝ} (hσ₀ : 1 ≤ σ) (hσ₁ : σ ≤ 17 / 16) :
    ∃ C > 0, ∀ y, IsUnitOdd y →
      let f := logFloorPower σ
      let h := green f
      0 < f y ∧ f y ≤ h y ∧
        K h y = (3 / 2 : ℝ≥0∞) * (h y - f y) ∧
        h y ≤ ENNReal.ofReal (C * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ)) :=
  critical_power_weight_of_gap hσ₀ hσ₁ critical_gap

/-! ### Sufficiency on a sub-domain -/

open scoped Classical in
/-- The inverse operator restricted to parents lying in `D`. -/
noncomputable def KOn (D : Set ℕ) (h : ℕ → ℝ≥0∞) (y : ℕ) : ℝ≥0∞ :=
  ∑' e : ℕ, if parent (e + 1) y ∈ D then KTerm h e y else 0

theorem KOn_le_K (D : Set ℕ) (h : ℕ → ℝ≥0∞) (y : ℕ) : KOn D h y ≤ K h y := by
  apply ENNReal.tsum_le_tsum
  intro e
  split_ifs
  · exact le_rfl
  · exact zero_le _

/-- Bounded sufficiency on every domain `D`: the weight is the global one. -/
theorem critical_log_floor_bounded_sufficient_on (D : Set ℕ)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hO : ψ =O[atTop] (fun t : ℝ => 1 / t)) :
    ∃ h : ℕ → ℝ≥0∞, ∃ B : ℝ,
      (∀ x, h x ≠ ⊤) ∧
      (∀ x, IsUnitOdd x → 0 < h x) ∧
      (∀ y, IsUnitOdd y → KOn D h y ≤ (3 / 2 : ℝ≥0∞) * h y) ∧
      (∀ x, IsUnitOdd x → ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal) ∧
      (∀ y, IsUnitOdd y → (h y).toReal ≤ B) := by
  obtain ⟨h, B, hfin, hpos, hs, hfloor, hB⟩ :=
    critical_log_floor_bounded_sufficient critical_gap ψ hψ hanti hO
  exact ⟨h, B, hfin, hpos, fun y hy => (KOn_le_K D h y).trans (hs y hy), hfloor, hB⟩

/-- Decaying sufficiency on every domain `D`. -/
theorem critical_log_floor_littleO_sufficient_on (D : Set ℕ)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hO : ψ =o[atTop] (fun t : ℝ => 1 / t)) :
    ∃ h : ℕ → ℝ≥0∞,
      (∀ x, h x ≠ ⊤) ∧
      (∀ x, IsUnitOdd x → 0 < h x) ∧
      (∀ y, IsUnitOdd y → KOn D h y ≤ (3 / 2 : ℝ≥0∞) * h y) ∧
      (∀ x, IsUnitOdd x → ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop, IsUnitOdd y → (h y).toReal < ε) := by
  obtain ⟨h, hfin, hpos, hs, hfloor, hdecay⟩ :=
    critical_log_floor_littleO_sufficient critical_gap ψ hψ hanti hO
  exact ⟨h, hfin, hpos, fun y hy => (KOn_le_K D h y).trans (hs y hy), hfloor, hdecay⟩

/-! ### Matching lower order for power floors -/

/-- On the full graph, a superharmonic weight above `c f_σ` on one ball is at least of order
`(1 + ln (y + 1)) ^ (1 - σ)` along arbitrarily large targets of any other ball. -/
theorem power_floor_lower_sequence {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    {σ : ℝ} (hσ : 1 ≤ σ)
    (h : ℕ → ℝ≥0∞) (hf : ∀ x, h x ≠ ⊤)
    (hs : ∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y)
    {c : ℝ} (hc : 0 < c)
    (floorBound : ∀ x, IsUnitOdd x → (x : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] →
      c * (1 + Real.log ((x : ℝ) + 1)) ^ (-σ) ≤ (h x).toReal) :
    ∃ C' > 0, ∀ N : ℕ, ∃ y ≥ N, IsUnitOdd y ∧ (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] ∧
      C' * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ) ≤ (h y).toReal := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hanti : AntitoneOn (fun t : ℝ => (1 + t) ^ (-σ)) (Set.Ici (Real.log 2)) := by
    intro s hs' t _ hst
    have hs0 : 0 < 1 + s := by have := Set.mem_Ici.mp hs'; linarith
    exact Real.rpow_le_rpow_of_exponent_nonpos hs0 (by linarith) (by linarith)
  obtain ⟨e, A, hA, C, hC, hseq⟩ :=
    critical_log_floor_discrete_control hell hk ha hb (fun t : ℝ => (1 + t) ^ (-σ)) hanti
      h hf hs hc floorBound
  set D := Real.log 3 with hDdef
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hA₀ : 0 ≤ A := hl2.trans hA
  set M := 1 + A + D with hMdef
  have hM : 0 < M := by positivity
  set E := ((e : ℝ) + 1) * Real.log 2 with hEdef
  set κ := D / 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hMσ : 0 < M ^ (-σ) := Real.rpow_pos_of_pos hM _
  have hκσ : 0 < κ ^ (1 - σ) := Real.rpow_pos_of_pos hκ _
  refine ⟨M ^ (-σ) * (κ ^ (1 - σ))⁻¹ / C, by positivity, ?_⟩
  intro N
  let n := max (max (2 ^ e * N + 3) ⌈2 * E / D⌉₊) 1
  have hn1 : 1 ≤ n := le_max_right ..
  have hnN : 2 ^ e * N + 3 ≤ n := (le_max_left ..).trans (le_max_left ..)
  have hnE : 2 * E / D ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans (le_max_left ..))
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨y, hy, hya, hylower, hyn⟩ := hseq n hn1
  have hp (m : ℕ) : m ≤ 3 ^ m := by
    induction m with
    | zero => simp
    | succ m ihm =>
        have hm : 0 < (3 : ℕ) ^ m := by positivity
        rw [pow_succ]
        omega
  have hNy : N ≤ y := by
    by_contra hcon
    have hmul := Nat.mul_le_mul_left (2 ^ e) (show y ≤ N by omega)
    have := (hp n).trans hylower
    omega
  have hy1 : 1 ≤ y := by have := hy.1; omega
  -- height of the target from below
  have hheight : (3 : ℕ) ^ n ≤ 2 ^ (e + 1) * (y + 1) := by
    have h2 : 2 ≤ 2 ^ e * y + 2 ^ e := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      nlinarith
    calc 3 ^ n ≤ 2 ^ e * y + 2 := hylower
      _ ≤ 2 ^ (e + 1) * (y + 1) := by rw [pow_succ]; nlinarith
  have hlog : (n : ℝ) * D ≤ E + Real.log ((y : ℝ) + 1) := by
    have hcast : ((3 : ℝ)) ^ n ≤ (2 : ℝ) ^ (e + 1) * ((y : ℝ) + 1) := by exact_mod_cast hheight
    have := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    simpa [hDdef, hEdef] using this
  have hE2 : 2 * E ≤ (n : ℝ) * D := (div_le_iff₀ hD).mp hnE
  have hL : κ * (n : ℝ) ≤ 1 + Real.log ((y : ℝ) + 1) := by
    rw [hκdef]; linarith
  have hκn : 0 < κ * (n : ℝ) := by positivity
  have hstep1 : (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ) ≤ κ ^ (1 - σ) * (n : ℝ) ^ (1 - σ) := by
    rw [← Real.mul_rpow hκ.le hnpos.le]
    exact Real.rpow_le_rpow_of_exponent_nonpos hκn hL (by linarith)
  have hT : 1 + (A + (n : ℝ) * D) ≤ M * (n : ℝ) := by
    rw [hMdef]; nlinarith
  have hT0 : 0 < 1 + (A + (n : ℝ) * D) := by positivity
  have hstep2 : M ^ (-σ) * (n : ℝ) ^ (1 - σ) ≤ (n : ℝ) * (1 + (A + (n : ℝ) * D)) ^ (-σ) := by
    have hpow : (M * (n : ℝ)) ^ (-σ) ≤ (1 + (A + (n : ℝ) * D)) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_nonpos hT0 hT (by linarith)
    have heq : M ^ (-σ) * (n : ℝ) ^ (1 - σ) = (n : ℝ) * (M * (n : ℝ)) ^ (-σ) := by
      rw [Real.mul_rpow hM.le hnpos.le, sub_eq_add_neg, Real.rpow_add hnpos, Real.rpow_one]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpow hnpos.le
  refine ⟨y, hNy, hy, hya, ?_⟩
  have hchain : M ^ (-σ) * (κ ^ (1 - σ))⁻¹ * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ) ≤
      C * (h y).toReal := by
    calc _ ≤ M ^ (-σ) * (κ ^ (1 - σ))⁻¹ * (κ ^ (1 - σ) * (n : ℝ) ^ (1 - σ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = M ^ (-σ) * (n : ℝ) ^ (1 - σ) := by field_simp
      _ ≤ (n : ℝ) * (1 + (A + (n : ℝ) * D)) ^ (-σ) := hstep2
      _ ≤ C * (h y).toReal := hyn
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith

#print axioms critical_weight
#print axioms critical_power_weight
#print axioms critical_log_floor_bounded_sufficient_on
#print axioms critical_log_floor_littleO_sufficient_on
#print axioms power_floor_lower_sequence

end CollatzShadowing.LogFloor
