import VerifiedTalmud.Catalog

namespace Talmud.FinancialStipulation
open Catalog
set_option autoImplicit false

def void (p : Person) (c m v : Prop) := p=«rav» ∧ ((c ∧ ¬m → v))

theorem gap (c : Prop) (x : c) : void «rav» c True False ∧ ¬void «rav» c False False := by
  unfold void at *
  grind

theorem independent (c m : Prop) : (void «rav» c m True ∧ void «rav» c m False) ↔ ¬c ∨ m := by
  unfold void at *
  grind

end Talmud.FinancialStipulation
