import VerifiedTalmud.Catalog

namespace Talmud.HouseholdBirth
open Catalog
set_option autoImplicit false

def birth (b l : Prop) := (l ↔ b)

theorem parallel (b l : Prop) (a : birth b l) : birth (¬b) (¬l) ∧ ¬birth (¬b) l := by
  unfold birth at *
  grind

theorem same (b l m : Prop) (a : birth b l) (c : birth b m) : (l ↔ m) ∧ (¬l → ¬b) := by
  unfold birth at *
  grind

end Talmud.HouseholdBirth
