import VerifiedTalmud.Catalog
/-! 68a:12. Each portion can leaven the dough unaided. Equal times represent simultaneous arrival. -/
namespace Talmud.LeavenArrivalTimes
open Catalog

def permitted (p : Person) (holy plain : Nat) := p = «shimon-bar-yochai» ∧ plain ≤ holy
theorem delay (h p d : Nat) : (permitted «shimon-bar-yochai» h p ∧ ¬ permitted «shimon-bar-yochai» h (p+d)) ↔
    p ≤ h ∧ h < p+d := by simp [permitted]
theorem reverse (h p : Nat) :
    (permitted «shimon-bar-yochai» h p ∧ permitted «shimon-bar-yochai» p h) ↔ h = p := by
  simp [permitted]; omega

end Talmud.LeavenArrivalTimes
