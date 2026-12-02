/-
Source: PROOF_EN.md §4, the bounded-target necessity in the real criterion.
Uses the finite inequality (9) and the existence of portal exponents
for both bounded and decaying upper weights.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.Necessity
import CollatzShadowing.LogFloor.PortalExponents
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

private theorem discrete_log_bound_eventually {ψ : ℝ → ℝ} {a d M : ℝ} (N : ℕ)
    (ha : Real.log 2 ≤ a) (hd : 0 < d)
    (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hbound : ∀ n : ℕ, 1 ≤ n → N ≤ n → (n : ℝ) * ψ (a + n * d) ≤ M) :
    ∀ᶠ t : ℝ in atTop, ‖ψ t‖ ≤ ((a + 2 * d) * M) * ‖(1 / t : ℝ)‖ := by
  have ha₀ : 0 ≤ a := (Real.log_nonneg (by norm_num)).trans ha
  let N' := max N 1
  have hN'_nat : 1 ≤ N' := le_max_right ..
  have hN' : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'_nat
  filter_upwards [eventually_ge_atTop (a + (N' : ℝ) * d)] with t ht
  have ht₀ : 0 < t := by
    have hh := mul_le_mul_of_nonneg_right hN' hd.le
    linarith
  have hdpos : (N' : ℝ) ≤ (t - a) / d :=
    (le_div_iff₀ hd).mpr (by linarith)
  have hdpos₀ := zero_le_one.trans (hN'.trans hdpos)
  let n := ⌊(t - a) / d⌋₊
  have hn' : N' ≤ n := (Nat.le_floor_iff hdpos₀).mpr hdpos
  have hn : 1 ≤ n := hN'_nat.trans hn'
  have hnN : N ≤ n := (le_max_left ..).trans hn'
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (n : ℝ) * d ≤ t - a :=
    (le_div_iff₀ hd).mp (Nat.floor_le hdpos₀)
  have hn₂ : t - a < ((n : ℝ) + 1) * d := by
    exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hseq : Real.log 2 ≤ a + (n : ℝ) * d := by
    have := mul_nonneg (show (0 : ℝ) ≤ n by positivity) hd.le
    linarith
  have hle : a + (n : ℝ) * d ≤ t := by linarith
  have htlog := hseq.trans hle
  have hanti' := hanti hseq htlog hle
  have hψt := hψ t htlog
  have hsize : t ≤ (a + 2 * d) * (n : ℝ) := by
    have h₀ := mul_nonneg (sub_nonneg.mpr hnreal) (add_nonneg ha₀ hd.le)
    nlinarith only [hn₂, h₀]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψt,
    abs_of_nonneg (one_div_nonneg.mpr ht₀.le), ← div_eq_mul_one_div]
  apply (le_div_iff₀ ht₀).mpr
  calc
    ψ t * t ≤ ψ t * ((a + 2 * d) * (n : ℝ)) := mul_le_mul_of_nonneg_left hsize hψt
    _ = (a + 2 * d) * ((n : ℝ) * ψ t) := by ring
    _ ≤ (a + 2 * d) * ((n : ℝ) * ψ (a + (n : ℝ) * d)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hanti' (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound n hn hnN) (by positivity)

theorem critical_log_floor_discrete_control {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (ψ : ℝ → ℝ)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (h : ℕ → ℝ≥0∞) (hf : ∀ x, h x ≠ ⊤)
    (hs : ∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y)
    {c : ℝ} (hc : 0 < c)
    (floorBound : ∀ x, IsUnitOdd x → (x : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] →
      c * ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal) :
    ∃ (e : ℕ) (A : ℝ), Real.log 2 ≤ A ∧ ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∃ y : ℕ, IsUnitOdd y ∧ (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] ∧
        3 ^ n ≤ 2 ^ e * y + 2 ∧
        (n : ℝ) * ψ (A + (n : ℝ) * Real.log 3) ≤ C * (h y).toReal := by
  obtain ⟨e, f, he, hf₁, hea, hfb⟩ := exists_portal_exponents (b := b) (k := k) hell ha
  let r := max ell (k + 1)
  let B : ℕ := 2 ^ (e + f) * (2 * 3 ^ r) + 1
  let A := Real.log (B : ℝ)
  let D := Real.log 3
  let C := (2 : ℝ) ^ (e + f) / (4 * c)
  have hB : 2 ≤ B := by
    have hp : 0 < 2 ^ (e + f) * (2 * 3 ^ r) := by positivity
    dsimp [B]
    omega
  have hA : Real.log 2 ≤ A :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨e, A, hA, C, hC, ?_⟩
  intro n hn
  obtain ⟨y, side, hy, hya, hymax, hylower, hside, hfinite⟩ :=
    finite_two_ball hell hk hn (by omega : 1 ≤ e) (by omega : 1 ≤ f) (by omega : f ≠ 1)
      hb hea hfb h hs
  have hr : max ell (k + n + 1) ≤ r + n := by dsimp [r]; omega
  have hyupper : y ≤ 2 * 3 ^ (r + n) :=
    hymax.le.trans (Nat.mul_le_mul_left _ (pow_le_pow_right' (by decide) hr))
  have hyn : 3 ^ n ≤ 2 ^ e * y + 2 := by
    have hn' : n ≤ max ell (k + n + 1) := by omega
    exact (pow_le_pow_right' (by decide : 1 ≤ (3 : ℕ)) hn').trans hylower
  refine ⟨y, hy, hya, hyn, ?_⟩
  have hsummands : ∀ i ∈ Finset.range n, c * ψ (A + (n : ℝ) * D) ≤ (h (side i)).toReal := by
    intro i hi
    obtain ⟨hui, hbi, huiHeight⟩ := hside i (Finset.mem_range.mp hi)
    have hheight : side i + 1 ≤ B * 3 ^ n := by
      calc
        _ ≤ 2 ^ (e + f) * (2 * 3 ^ (r + n)) + 1 :=
          Nat.add_le_add_right (huiHeight.trans (Nat.mul_le_mul_left _ hyupper)) _
        _ = (2 ^ (e + f) * (2 * 3 ^ r)) * 3 ^ n + 1 := by rw [pow_add]; ring
        _ ≤ (2 ^ (e + f) * (2 * 3 ^ r)) * 3 ^ n + 3 ^ n :=
          Nat.add_le_add_left (one_le_pow₀ (by decide : 1 ≤ (3 : ℕ))) _
        _ = _ := by dsimp [B]; ring
    have hcast : (side i : ℝ) + 1 ≤ (B : ℝ) * 3 ^ n := by exact_mod_cast hheight
    have hlog := Real.log_le_log (by positivity : 0 < (side i : ℝ) + 1) hcast
    rw [Real.log_mul (by positivity : (B : ℝ) ≠ 0) (by positivity), Real.log_pow] at hlog
    have hmember : Real.log 2 ≤ Real.log ((side i : ℝ) + 1) := by
      have hh := hui.1
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (show 2 ≤ side i + 1 by omega)
    have hantiReal := hanti hmember (hmember.trans hlog) hlog
    exact (mul_le_mul_of_nonneg_left hantiReal hc.le).trans (floorBound (side i) hui hbi)
  have hsum : (n : ℝ) * (c * ψ (A + (n : ℝ) * D)) ≤
      ∑ i ∈ Finset.range n, (h (side i)).toReal := by
    simpa using Finset.sum_le_sum hsummands
  have hRHSfinite : (2 : ℝ≥0∞) ^ (e + f) * h y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (hf _)
  have hreal := ENNReal.toReal_mono hRHSfinite hfinite
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun i _ => hf (side i))] at hreal
  change _ ≤ (2 : ℝ) ^ (e + f) / (4 * c) * (h y).toReal
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr
  calc
    _ = 4 * ((n : ℝ) * (c * ψ (A + (n : ℝ) * D))) := by ring
    _ ≤ 4 * (∑ i ∈ Finset.range n, (h (side i)).toReal) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (2 : ℝ) ^ (e + f) * (h y).toReal := hreal

/-- Necessity of the critical order for the bounded-target criterion. -/
theorem critical_log_floor_necessary {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (h : ℕ → ℝ≥0∞) (hf : ∀ x, h x ≠ ⊤)
    (hs : ∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y)
    {c H : ℝ} (hc : 0 < c)
    (floorBound : ∀ x, IsUnitOdd x → (x : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] →
      c * ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal)
    (ceiling : ∀ y, IsUnitOdd y → (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] →
      (h y).toReal ≤ H) :
    ψ =O[atTop] (fun t : ℝ => 1 / t) := by
  obtain ⟨_, A, hA, C, hC, hseq⟩ :=
    critical_log_floor_discrete_control hell hk ha hb ψ hanti h hf hs hc floorBound
  have hD : 0 < Real.log 3 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound ((A + 2 * Real.log 3) * (C * H))
  apply discrete_log_bound_eventually (a := A) (d := Real.log 3) (M := C * H) 0 hA hD hψ hanti
  intro n hn _
  obtain ⟨y, hy, hya, _, hybound⟩ := hseq n hn
  exact hybound.trans (mul_le_mul_of_nonneg_left (ceiling y hy hya) hC.le)

/-- Necessity of the little-o order for the decaying-target criterion. -/
theorem critical_log_floor_littleO_necessary {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 ≤ ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (h : ℕ → ℝ≥0∞) (hf : ∀ x, h x ≠ ⊤)
    (hs : ∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y)
    {c : ℝ} (hc : 0 < c)
    (floorBound : ∀ x, IsUnitOdd x → (x : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] →
      c * ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal)
    (decay : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop,
      IsUnitOdd y → (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] → (h y).toReal < ε) :
    ψ =o[atTop] (fun t : ℝ => 1 / t) := by
  obtain ⟨e, A, hA, C, hC, hseq⟩ :=
    critical_log_floor_discrete_control hell hk ha hb ψ hanti h hf hs hc floorBound
  let D := Real.log 3
  have hD : 0 < D := Real.log_pos (by norm_num)
  have hA₀ : 0 ≤ A := (Real.log_nonneg (by norm_num)).trans hA
  have hscale : 0 < A + 2 * D := by linarith
  apply IsLittleO.of_bound
  intro ε he
  let B := ε / (A + 2 * D) / C
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (decay B hB)
  let N := 2 ^ e * Y + 3
  have heq : (A + 2 * D) * (C * B) = ε := by
    dsimp [B]
    field_simp [hC.ne', hscale.ne']
    <;> ring
  have hctl : ∀ n : ℕ, 1 ≤ n → N ≤ n → (n : ℝ) * ψ (A + n * D) ≤ C * B := by
    intro n hn hnN
    obtain ⟨y, hy, hya, hylower, hyn⟩ := hseq n hn
    have hp (m : ℕ) : m ≤ 3 ^ m := by
      induction m with
      | zero => simp
      | succ m ihm =>
          have hm : 0 < (3 : ℕ) ^ m := by positivity
          rw [pow_succ]
          omega
    have hYn : Y ≤ y := by
      by_contra hn'
      have hmul := Nat.mul_le_mul_left (2 ^ e) (show y ≤ Y by omega)
      have := (hp n).trans hylower
      dsimp [N] at hnN
      omega
    exact hyn.trans (mul_le_mul_of_nonneg_left (hY y hYn hy hya).le hC.le)
  simpa only [heq] using discrete_log_bound_eventually N hA hD hψ hanti hctl

#print axioms critical_log_floor_littleO_necessary
#print axioms critical_log_floor_necessary

end CollatzShadowing.LogFloor
