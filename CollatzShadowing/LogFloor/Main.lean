/-
Source: PROOF_EN.md §§1–4, the critical logarithmic theorem.
Both equivalences are conditional on Gap (103/200).
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.GreenDecay
import CollatzShadowing.LogFloor.GreenPower
import CollatzShadowing.LogFloor.LogNecessity

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

structure FloorWeight (ψ : ℝ → ℝ) (b : ℤ) (k : ℕ) where
  weight : ℕ → ℝ≥0∞
  finite : ∀ x, weight x ≠ ⊤
  positive : ∀ x, IsUnitOdd x → 0 < weight x
  superharmonic : ∀ y, IsUnitOdd y → K weight y ≤ (3 / 2 : ℝ≥0∞) * weight y
  constant : ℝ
  constant_pos : 0 < constant
  floor : ∀ x, IsUnitOdd x → (x : ℤ) ≡ b [ZMOD (3 : ℤ) ^ k] →
    constant * ψ (Real.log ((x : ℝ) + 1)) ≤ (weight x).toReal

def WeightBoundedOn (h : ℕ → ℝ≥0∞) (a : ℤ) (ell : ℕ) : Prop :=
  ∃ H : ℝ, ∀ y, IsUnitOdd y → (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] → (h y).toReal ≤ H

def WeightDecaysOn (h : ℕ → ℝ≥0∞) (a : ℤ) (ell : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℕ in atTop, IsUnitOdd y →
    (y : ℤ) ≡ a [ZMOD (3 : ℤ) ^ ell] → (h y).toReal < ε

theorem critical_log_floor_iff_of_gap {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2))) :
    (∃ w : FloorWeight ψ b k, WeightBoundedOn w.weight a ell) ↔
      ψ =O[atTop] (fun t : ℝ => 1 / t) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨H, hH⟩ := hw
    exact critical_log_floor_necessary hell hk ha hb ψ (fun t ht => (hψ t ht).le)
      hanti w.weight w.finite w.superharmonic w.constant_pos w.floor hH
  · intro hO
    obtain ⟨h, B, hfin, hpos, hs, hfloor, hB⟩ :=
      critical_log_floor_bounded_sufficient hgap ψ (fun t ht => (hψ t ht).le) hanti hO
    exact ⟨⟨h, hfin, hpos, hs, 1, by norm_num, fun x hx _ => by simpa using hfloor x hx⟩,
      ⟨B, fun y hy _ => hB y hy⟩⟩

theorem critical_log_floor_decay_iff_of_gap {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (hgap : Gap ((103 : ℝ≥0∞) / 200))
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2))) :
    (∃ w : FloorWeight ψ b k, WeightDecaysOn w.weight a ell) ↔
      ψ =o[atTop] (fun t : ℝ => 1 / t) := by
  constructor
  · rintro ⟨w, hdecay⟩
    exact critical_log_floor_littleO_necessary hell hk ha hb ψ (fun t ht => (hψ t ht).le)
      hanti w.weight w.finite w.superharmonic w.constant_pos w.floor hdecay
  · intro hO
    obtain ⟨h, hfin, hpos, hs, hfloor, hdecay⟩ :=
      critical_log_floor_littleO_sufficient hgap ψ hψ hanti hO
    refine ⟨⟨h, hfin, hpos, hs, 1, by norm_num, fun x hx _ => by simpa using hfloor x hx⟩, ?_⟩
    intro ε he
    filter_upwards [hdecay ε he] with y hy
    exact fun hunit _ => hy hunit

/-- The power-floor Green weight and its exact equation, conditional on the gap. -/
theorem critical_power_weight_of_gap {σ : ℝ} (hσ₀ : 1 ≤ σ) (hσ₁ : σ ≤ 17 / 16)
    (hgap : Gap ((103 : ℝ≥0∞) / 200)) :
    ∃ C > 0, ∀ y, IsUnitOdd y →
      let f := logFloorPower σ
      let h := green f
      0 < f y ∧ f y ≤ h y ∧
        K h y = (3 / 2 : ℝ≥0∞) * (h y - f y) ∧
        h y ≤ ENNReal.ofReal (C * (1 + Real.log ((y : ℝ) + 1)) ^ (1 - σ)) := by
  obtain ⟨C, hC, hbound⟩ := power_green_bound hσ₀ hσ₁ hgap
  refine ⟨C, hC, fun y hy => ⟨?_, le_green _ _, K_green _ _ ENNReal.ofReal_ne_top,
    hbound y hy⟩⟩
  have hn := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg y))
  unfold logFloorPower
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

#print axioms critical_log_floor_iff_of_gap
#print axioms critical_log_floor_decay_iff_of_gap
#print axioms critical_power_weight_of_gap

end CollatzShadowing.LogFloor
