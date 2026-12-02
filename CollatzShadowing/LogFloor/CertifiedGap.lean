/-
Source: PROOF_EN.md §1, the complete numerical certificate for the critical tilt.
AI-assisted + Piero Borgatta, 2 December 2026.
-/
import CollatzShadowing.LogFloor.CriticalGridInitialization
import CollatzShadowing.LogFloor.ReflectedFinite
import CollatzShadowing.LogFloor.GapTransfer
import CollatzShadowing.LogFloor.Main

open Filter Asymptotics
open scoped ENNReal

namespace CollatzShadowing.LogFloor

theorem critical_gap : Gap ((103 : ℝ≥0∞) / 200) :=
  critical_gap_of_reflected criticalPotential critical_head_mass.le
    (fun n hn => critical_initial_envelope n hn.1 hn.2)
    (fun _ hn => ReflectedCertificate.critical_reflected_rate hn)
    ReflectedCertificate.critical_reflected_four.le

/-- The critical logarithmic criterion for a weight bounded on the target ball. -/
theorem critical_log_floor_iff {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2))) :
    (∃ w : FloorWeight ψ b k, WeightBoundedOn w.weight a ell) ↔
      ψ =O[atTop] (fun t : ℝ => 1 / t) :=
  critical_log_floor_iff_of_gap hell hk ha hb critical_gap ψ hψ hanti

/-- The critical logarithmic criterion for a weight tending to zero on the target ball. -/
theorem critical_log_floor_decay_iff {a b : ℤ} {ell k : ℕ}
    (hell : 1 ≤ ell) (hk : 1 ≤ k) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ∀ t ≥ Real.log 2, 0 < ψ t)
    (hanti : AntitoneOn ψ (Set.Ici (Real.log 2))) :
    (∃ w : FloorWeight ψ b k, WeightDecaysOn w.weight a ell) ↔
      ψ =o[atTop] (fun t : ℝ => 1 / t) :=
  critical_log_floor_decay_iff_of_gap hell hk ha hb critical_gap ψ hψ hanti

#print axioms critical_gap
#print axioms critical_log_floor_iff
#print axioms critical_log_floor_decay_iff

end CollatzShadowing.LogFloor
