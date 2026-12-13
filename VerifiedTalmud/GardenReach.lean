import VerifiedTalmud.Catalog

namespace Talmud.GardenReach
open Catalog
set_option autoImplicit false

def upper (p : Person) (distance reach : Nat) :=
  p = «rabbi-meir» ∨ (p = «shimon-bar-yochai» ∧ distance ≤ reach)

theorem boundary (d r : Nat) : (upper «rabbi-meir» d r ∧ ¬upper «shimon-bar-yochai» d r) ↔ r < d := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold upper at *
  grind

theorem extension (d r n : Nat) :
    (¬upper «shimon-bar-yochai» d r ∧ upper «shimon-bar-yochai» d (r+n)) ↔ r < d ∧ d-r ≤ n := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold upper at *
  grind

end Talmud.GardenReach
