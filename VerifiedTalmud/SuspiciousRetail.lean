import VerifiedTalmud.Catalog

namespace Talmud.SuspiciousRetail
open Catalog
set_option autoImplicit false

def excluded (p : Person) (direct mixture : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∨ (p = «shimon-bar-yochai» ∧ (direct ∨ mixture))

theorem boundary (d m : Prop) :
    excluded «rabbi-yehudah-b-ilai» d m ∧ ¬excluded «shimon-bar-yochai» d m ↔ ¬d ∧ ¬m := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold excluded at *
  grind

theorem admixture (d m : Prop) :
    excluded «shimon-bar-yochai» d m ∧ ¬excluded «shimon-bar-yochai» d False ↔ m ∧ ¬d := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold excluded at *
  grind

end Talmud.SuspiciousRetail
