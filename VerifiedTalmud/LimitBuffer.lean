import VerifiedTalmud.Catalog
/-! 105a:8–9. DISPUTE Express the distance beyond the marked boundary in whole cubits. -/
namespace Talmud.LimitBuffer
open Catalog

def enter (p : Person) (d : Nat) := d = 0 ∨ (p = «shimon-bar-yochai» ∧ d ≤ 15)

theorem band (p : Person) (e : p ≠ «shimon-bar-yochai») (d : Nat) :
    (enter «shimon-bar-yochai» d ∧ ¬ enter p d) ↔ 1 ≤ d ∧ d ≤ 15 := by
  simp [enter,e]; omega

theorem final (d : Nat) : (enter «shimon-bar-yochai» d ∧ ¬ enter «shimon-bar-yochai» (d+1)) ↔ d = 15 := by
  simp [enter]; omega

end Talmud.LimitBuffer
