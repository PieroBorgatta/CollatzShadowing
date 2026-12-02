/-
Source: PROOF_EN.md §3, the fixed-source ingredient of the little-o case.
Each fixed odd source contributes vanishing Green mass to high unit targets.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.BoundedSufficiency

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

def unitSourceMass (x u : ℕ) : ℝ≥0∞ := if u = x then 1 else 0

private theorem positive_exponent_of_odd {u : ℕ} (hu : Odd u) : 0 < syracuseExponent u := by
  by_contra hn
  have hexp : syracuseExponent u = 0 := by omega
  have hstep : syracuseStepWithExponent 0 u = S u := by
    simp [S, hexp, syracuseStepWithExponent, syracuseNumerator]
  have hh := pow_mul_syracuseStepWithExponent_eq_of_exponent hexp
  rw [pow_zero, one_mul, hstep] at hh
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := syracuse_odd u
  omega

private theorem forward_trace_affine (x : ℕ) (hx : Odd x) (i : ℕ) :
    3 * ((S^[i]) x) + 1 = 2 ^ (forwardExtra x i + 1) * ((S^[i + 1]) x) := by
  have hodd : Odd ((S^[i]) x) := by
    cases i with
    | zero => exact hx
    | succ i => rw [Function.iterate_succ_apply']; exact syracuse_odd _
  have hp := positive_exponent_of_odd hodd
  have he : forwardExtra x i + 1 = syracuseExponent ((S^[i]) x) := by
    unfold forwardExtra
    omega
  have hh := pow_mul_syracuseStepWithExponent_eq_of_exponent
    (rfl : syracuseExponent ((S^[i]) x) = syracuseExponent ((S^[i]) x))
  rw [Function.iterate_succ_apply', he]
  exact hh.symm

private theorem singleton_depth_le (x : ℕ) {y : ℕ} (hy : IsUnitOdd y) (k : ℕ) :
    (discountedK^[k]) (unitSourceMass x) y ≤
      if (S^[k]) x = y then
        ((2 : ℝ≥0∞)⁻¹) ^ (∑ i ∈ Finset.range k, forwardExtra x i) else 0 := by
  classical
  rw [discounted_depth_eq_tsum]
  by_cases hx : ∃ w : InverseWord k, sourceOf k w y = some x
  · obtain ⟨w, hw⟩ := hx
    have hu := sourceOf_exact hy w hw
    have he := (inverse_word_forward_trace hy w hw).2
    rw [if_pos hu, tsum_eq_single w, discountedPathTerm, hw]
    · simp [unitSourceMass, he]
    · intro w' hne
      unfold discountedPathTerm
      cases hw' : sourceOf k w' y with
      | none => rfl
      | some x' =>
          have hnx : x' ≠ x := by
            intro hxc
            subst x'
            exact hne (sourceOf_injective hy w' w hw' hw)
          simp [unitSourceMass, hnx]
  · have hh : (∑' w : InverseWord k, discountedPathTerm (unitSourceMass x) w y) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro w
      unfold discountedPathTerm
      cases hw : sourceOf k w y with
      | none => rfl
      | some x' =>
          have hnx : x' ≠ x := fun he => hx ⟨w, he ▸ hw⟩
          simp [unitSourceMass, hnx]
    rw [hh]
    exact zero_le _

theorem green_fixed_source_eventually_small {x : ℕ} (hx : Odd x) (B : ℕ) :
    ∀ᶠ y : ℕ in atTop, IsUnitOdd y → green (unitSourceMass x) y ≤ ((2 : ℝ≥0∞)⁻¹) ^ B := by
  have hlog : Tendsto (fun y : ℕ => Real.log ((y : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlarge := hlog.eventually_gt_atTop (logGain ^ (B + 1) * Real.log ((x : ℝ) + 1))
  filter_upwards [hlarge] with y hlarge'
  intro hy
  unfold green
  exact (ENNReal.tsum_le_tsum (singleton_depth_le x hy)).trans
    (fixed_source_return_mass (fun i => (S^[i]) x) (forwardExtra x) y B
      (forward_trace_affine x hx) hlarge')

theorem green_mono {f g : ℕ → ℝ≥0∞} (h : f ≤ g) (y : ℕ) :
    green f y ≤ green g y := by
  apply ENNReal.tsum_le_tsum
  intro k
  induction k generalizing y with
  | zero => exact h y
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', discountedK, discountedK]
      exact mul_le_mul_right (K_mono ih y) _

theorem green_const_mul (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (y : ℕ) :
    green (fun x => a * f x) y = a * green f y := by
  unfold green
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', discountedK, discountedK,
        show (discountedK^[k]) (fun x => a * f x) = fun x => a * (discountedK^[k]) f x
          from funext ih, K_const_mul]
      exact mul_left_comm _ _ _

private theorem K_add (f g : ℕ → ℝ≥0∞) (y : ℕ) :
    K (fun x => f x + g x) y = K f y + K g y := by
  unfold K
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro e
  unfold KTerm
  split_ifs
  · rw [mul_add]
  · simp

theorem green_add (f g : ℕ → ℝ≥0∞) (y : ℕ) :
    green (fun x => f x + g x) y = green f y + green g y := by
  unfold green
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro k
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', discountedK, discountedK, discountedK,
        show (discountedK^[k]) (fun x => f x + g x) =
          fun x => (discountedK^[k]) f x + (discountedK^[k]) g x from funext ih, K_add, mul_add]

private theorem green_zero (y : ℕ) : green (fun _ => 0) y = 0 := by
  simpa using green_const_mul 0 (fun _ => 0) y

private theorem green_sum (s : Finset ℕ) (f : ℕ → ℕ → ℝ≥0∞) (y : ℕ) :
    green (fun x => ∑ i ∈ s, f i x) y = ∑ i ∈ s, green (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using green_zero y
  | @insert a s ha ih =>
      rw [show (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x by
        funext x; exact Finset.sum_insert ha, green_add, Finset.sum_insert ha, ih]

private theorem half_add_half_ennreal (ε : ℝ≥0∞) : ε / 2 + ε / 2 = ε := by
  rw [← ENNReal.add_div, ← two_mul, ENNReal.mul_div_right_comm,
    ENNReal.div_self (by norm_num) (by simp), one_mul]

/-- Every input supported on finitely many odd sources contributes arbitrarily
little mass at high unit targets. -/
theorem finite_source_green_eventually_small (s : Finset ℕ) (f : ℕ → ℝ≥0∞)
    (hf : ∀ x ∈ s, f x ≠ ⊤) (hs : ∀ x ∈ s, f x ≠ 0 → Odd x) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ y : ℕ in atTop, IsUnitOdd y →
      green (fun u => ∑ x ∈ s, f x * unitSourceMass x u) y ≤ ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
      filter_upwards with y
      intro _
      simpa [green_zero] using he.le
  | @insert x s hx ih =>
      by_cases hfx : f x = 0
      · have ht := ih (fun z hz => hf z (Finset.mem_insert_of_mem hz))
          (fun z hz => hs z (Finset.mem_insert_of_mem hz)) he
        filter_upwards [ht] with y hy
        intro hunit
        simpa [Finset.sum_insert hx, hfx] using hy hunit
      have hε : 0 < ε / 2 := ENNReal.div_pos he.ne' (by simp)
      have ht := ih (fun z hz => hf z (Finset.mem_insert_of_mem hz))
        (fun z hz => hs z (Finset.mem_insert_of_mem hz)) hε
      have hχ : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
      have hlim := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hχ)
        (Or.inr (hf x (Finset.mem_insert_self _ _)))
      have hev : ∀ᶠ B : ℕ in atTop, f x * ((2 : ℝ≥0∞)⁻¹) ^ B < ε / 2 := by
        have hlim' : Tendsto (fun B : ℕ => f x * ((2 : ℝ≥0∞)⁻¹) ^ B) atTop (nhds 0) := by
          simpa using hlim
        exact hlim'.eventually (gt_mem_nhds hε)
      obtain ⟨B, hB⟩ := eventually_atTop.1 hev
      have hmass := green_fixed_source_eventually_small (hs x (Finset.mem_insert_self _ _) hfx) B
      filter_upwards [ht, hmass] with y htail hhead
      intro hy
      rw [green_sum, Finset.sum_insert hx, green_const_mul, ← green_sum]
      have hfirst := (mul_le_mul_right (hhead hy) (f x)).trans (hB B le_rfl).le
      exact (add_le_add hfirst (htail hy)).trans_eq (half_add_half_ennreal ε)

/-- An input eventually dominated by every multiple of the critical floor
has a Green sum that tends to zero through the unit targets. -/
theorem green_eventually_small_of_critical_domination (f : ℕ → ℝ≥0∞)
    (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (hf : ∀ x, f x ≠ ⊤) (hs : ∀ x, f x ≠ 0 → Odd x)
    (hsmall : ∀ c : ℝ≥0∞, 0 < c → c ≠ ⊤ →
      ∃ N : ℕ, ∀ x ≥ N, f x ≤ c * logFloorPower 1 x)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ y : ℕ in atTop, IsUnitOdd y → green f y ≤ ε := by
  by_cases hε : ε = ⊤
  · subst ε; exact Eventually.of_forall (fun _ _ => le_top)
  let c : ℝ≥0∞ := (ε / 2) / 307
  have hc : 0 < c := ENNReal.div_pos (ENNReal.div_pos he.ne' (by simp)).ne' (by simp)
  have hcfin : c ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hε (by norm_num)) (by norm_num)
  obtain ⟨N, hN⟩ := hsmall c hc hcfin
  let smallSources (x : ℕ) := ∑ u ∈ Finset.range N, f u * unitSourceMass u x
  have hin : f ≤ fun x => smallSources x + c * logFloorPower 1 x := by
    intro x
    by_cases h : x < N
    · have h₁ : f x ≤ smallSources x := by
        calc
          _ = f x * unitSourceMass x x := by simp [unitSourceMass]
          _ ≤ _ := by
            have hnonneg : ∀ i ∈ Finset.range N, 0 ≤ f i * unitSourceMass i x :=
              fun _ _ => zero_le _
            exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr h)
      exact h₁.trans le_self_add
    · exact (hN x (by omega)).trans le_add_self
  have hehalf : 0 < ε / 2 := ENNReal.div_pos he.ne' (by simp)
  have hevent := finite_source_green_eventually_small (Finset.range N) f
    (fun x _ => hf x) (fun x _ => hs x) hehalf
  filter_upwards [hevent] with y hprefix
  intro hy
  have hc_mul : c * (307 : ℝ≥0∞) = ε / 2 :=
    ENNReal.div_mul_cancel (by norm_num) (by simp)
  calc
    _ ≤ green (fun x => smallSources x + c * logFloorPower 1 x) y := green_mono hin y
    _ = green smallSources y + c * green (logFloorPower 1) y := by rw [green_add, green_const_mul]
    _ ≤ ε / 2 + c * 307 :=
      add_le_add (hprefix hy) (mul_le_mul_right (critical_green_lt_307 y hy hgap).le c)
    _ = _ := by rw [hc_mul, half_add_half_ennreal]

noncomputable def psiLogInput (ψ : ℝ → ℝ) (x : ℕ) : ℝ≥0∞ :=
  if IsUnitOdd x then ENNReal.ofReal (ψ (Real.log ((x : ℝ) + 1))) else 0

/-- Sufficiency in the case where the upper weight is required to decay. -/
theorem critical_log_floor_littleO_sufficient (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2)))
    (hO : ψ =o[atTop] (fun t : ℝ => 1 / t)) :
    ∃ h : ℕ → ℝ≥0∞,
      (∀ x, h x ≠ ⊤) ∧
      (∀ x, IsUnitOdd x → 0 < h x) ∧
      (∀ y, IsUnitOdd y → K h y ≤ (3 / 2 : ℝ≥0∞) * h y) ∧
      (∀ x, IsUnitOdd x → ψ (Real.log ((x : ℝ) + 1)) ≤ (h x).toReal) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop, IsUnitOdd y → (h y).toReal < ε) := by
  let f := psiLogInput ψ
  let g := green f
  let h (x : ℕ) := if IsUnitOdd x then g x else 0
  have hf (x : ℕ) : f x ≠ ⊤ := by by_cases hx : IsUnitOdd x <;> simp [f, psiLogInput, hx]
  have hu (x : ℕ) (hx : IsUnitOdd x) : Real.log 2 ≤ Real.log ((x : ℝ) + 1) := by
    apply Real.log_le_log (by norm_num)
    have hmod := hx.1
    exact_mod_cast (show 2 ≤ x + 1 by omega)
  obtain ⟨M, hM, hdom⟩ := floor_le_multiple (fun t ht => (hψ t ht).le) hanti hO.isBigO
  have hdom' : f ≤ fun x => ENNReal.ofReal M * logFloorPower 1 x := by
    intro x
    by_cases hx : IsUnitOdd x
    · simp only [f, psiLogInput, if_pos hx, logFloorPower, Real.rpow_one]
      rw [← ENNReal.ofReal_mul hM.le]
      exact ENNReal.ofReal_le_ofReal (hdom _ (hu x hx))
    · simp [f, psiLogInput, hx]
  have hgf (x : ℕ) (hx : IsUnitOdd x) : g x ≠ ⊤ := by
    have hg := green_mono hdom' x
    rw [green_const_mul] at hg
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((critical_green_lt_307 x hx hgap).trans_le le_top).ne) hg
  have hh (x : ℕ) (hx : IsUnitOdd x) : h x = g x := if_pos hx
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : IsUnitOdd x
    · rw [hh x hx]
      exact hgf x hx
    · simp [h, hx]
  · intro x hx
    rw [hh x hx]
    have hpos : 0 < f x := by
      exact (by simpa only [f, psiLogInput, if_pos hx] using
        ENNReal.ofReal_pos.mpr (hψ _ (hu x hx)))
    exact hpos.trans_le (le_green f x)
  · intro y hy
    rw [K_congr_on_units hh, hh y hy]
    exact green_superharmonic f y (hf y)
  · intro x hx
    rw [hh x hx]
    have hbound := ENNReal.toReal_mono (hgf x hx) (le_green f x)
    simpa [f, psiLogInput, hx, ENNReal.toReal_ofReal (hψ _ (hu x hx)).le] using hbound
  · intro ε he
    have hs (x : ℕ) : f x ≠ 0 → Odd x := by
      by_cases hx : IsUnitOdd x
      · intro _
        exact ⟨x / 2, by have := hx.1; omega⟩
      · simp [f, psiLogInput, hx]
    have hsmall (c : ℝ≥0∞) (hc : 0 < c) (hcf : c ≠ ⊤) :
        ∃ N : ℕ, ∀ x ≥ N, f x ≤ c * logFloorPower 1 x := by
      have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcf
      have ht := hO.bound (show 0 < c.toReal / 2 by positivity)
      obtain ⟨T, hT⟩ := eventually_atTop.1 ht
      have htend : Tendsto (fun x : ℕ => Real.log ((x : ℝ) + 1)) atTop atTop :=
        Real.tendsto_log_atTop.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually_ge_atTop (max T 1))
      refine ⟨N, ?_⟩
      intro x hx
      by_cases hux : IsUnitOdd x
      · let t := Real.log ((x : ℝ) + 1)
        have hTx : T ≤ t := (le_max_left ..).trans (hN x hx)
        have ht₁ : 1 ≤ t := (le_max_right ..).trans (hN x hx)
        have ht₀ := zero_lt_one.trans_le ht₁
        have hnorm := hT t hTx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hψ _ (hu x hux)).le,
          abs_of_nonneg (one_div_nonneg.mpr ht₀.le)] at hnorm
        have hb : ψ t ≤ c.toReal * (1 + t)⁻¹ := by
          calc
            _ ≤ c.toReal / 2 * (1 / t) := hnorm
            _ = c.toReal / (2 * t) := by ring
            _ ≤ c.toReal / (1 + t) :=
              div_le_div_of_nonneg_left hcR.le (by linarith) (by linarith)
            _ = _ := div_eq_mul_inv _ _
        simp only [f, psiLogInput, if_pos hux, logFloorPower, Real.rpow_one]
        rw [← ENNReal.ofReal_toReal hcf, ← ENNReal.ofReal_mul hcR.le]
        exact ENNReal.ofReal_le_ofReal hb
      · simp [f, psiLogInput, hux]
    have hevent := green_eventually_small_of_critical_domination f hgap hf hs hsmall
      (ENNReal.ofReal_pos.mpr (show 0 < ε / 2 by positivity))
    filter_upwards [hevent] with y hy
    intro hunit
    rw [hh y hunit]
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hy hunit)
    rw [ENNReal.toReal_ofReal (by positivity)] at hr
    linarith

#print axioms critical_log_floor_littleO_sufficient
#print axioms green_mono
#print axioms green_const_mul
#print axioms green_add
#print axioms finite_source_green_eventually_small
#print axioms green_fixed_source_eventually_small
#print axioms green_eventually_small_of_critical_domination

end CollatzShadowing.LogFloor
