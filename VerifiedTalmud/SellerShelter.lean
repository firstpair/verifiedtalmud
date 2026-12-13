import VerifiedTalmud.Catalog

namespace Talmud.SellerShelter
open Catalog
set_option autoImplicit false

def trade (s r : Prop) := (¬s ∧ ¬r)

theorem season (s : Prop) : (trade s False ∧ ¬ trade s True) ↔ ¬s := by
  unfold trade at *
  grind

theorem joint (s r a b : Prop) : trade (s ∨ a) (r ∨ b) ↔ trade s r ∧ trade a b := by
  unfold trade at *
  grind

end Talmud.SellerShelter
