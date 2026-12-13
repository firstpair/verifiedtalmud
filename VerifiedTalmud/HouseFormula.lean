import VerifiedTalmud.Catalog

namespace Talmud.HouseFormula
open Catalog
set_option autoImplicit false

def binds (o d s : Prop) := (o ∨ ¬(d ∨ s))

theorem change (d s : Prop) : (binds True d s ∧ ¬binds False d s) ↔ d ∨ s := by
  unfold binds at *
  grind

theorem substitute (o : Prop) : (binds o True False ↔ binds o False True) ∧ (binds o True True ↔ o) := by
  unfold binds at *
  grind

end Talmud.HouseFormula
