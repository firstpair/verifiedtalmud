import VerifiedTalmud.Catalog

namespace Talmud.BrightAdmission
open Catalog
set_option autoImplicit false

def numbers (p : Person) (n : Nat) := (p=«abaye» ∧ 36≤n) ∨ (p=«shimon-bar-yochai» ∧ (n=2 ∨ n=100 ∨ n=1000))

theorem sameGroup (n : Nat) (h : numbers «shimon-bar-yochai» n) : numbers «abaye» n ↔ 100≤n := by
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold numbers at *
  grind

theorem differentGroups (n : Nat) (h : numbers «abaye» n) : numbers «shimon-bar-yochai» 2 ∧ n-2≥34 ∧ ¬numbers «abaye» 2 := by
  have distinct : «abaye» ≠ «shimon-bar-yochai» := by decide
  unfold numbers at *
  grind

end Talmud.BrightAdmission
