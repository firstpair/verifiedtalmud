import VerifiedTalmud.Catalog

namespace Talmud.RescueExpense
open Catalog
set_option autoImplicit false

def duty (p h a : Prop) := ((p → a) ∧ (h → a))

theorem gap (p h : Prop) : (duty p False False ∧ ¬duty p h False) ↔ ¬p ∧ h := by
  unfold duty at *
  grind

theorem extension (p h a : Prop) (x : duty p h a) : duty p False a ∧ duty False h a ∧ (¬a → ¬p ∧ ¬h) := by
  unfold duty at *
  grind

end Talmud.RescueExpense
