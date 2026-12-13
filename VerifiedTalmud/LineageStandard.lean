import VerifiedTalmud.Catalog

namespace Talmud.LineageStandard
open Catalog
set_option autoImplicit false

def threshold (p : Person) (e l r : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (l≤e ∧ e<r)

theorem higher (e l r : Nat) (x : threshold «rabbi-yehoshua-b-hananyah» e l r) : l<r ∧ ¬threshold «rabbi-yehoshua-b-hananyah» e r l := by
  unfold threshold at *
  grind

theorem witness (l r : Nat) : (∃ e, threshold «rabbi-yehoshua-b-hananyah» e l r) ↔ l<r := by
  unfold threshold at *
  grind

end Talmud.LineageStandard
