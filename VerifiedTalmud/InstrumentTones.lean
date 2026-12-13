import VerifiedTalmud.Catalog

namespace Talmud.InstrumentTones
open Catalog
set_option autoImplicit false

def instrument (p : Person) (c t : Nat) := p=«rav-nahman-b-yitzhak» ∧ ((c=10 ∨ c=100) ∧ t=10*c)

theorem totals (c t : Nat) (h : instrument «rav-nahman-b-yitzhak» c t) : (t=100 ∨ t=1000) ∧ (100<t ↔ c=100) := by
  unfold instrument at *
  grind

theorem ratio (c t d u : Nat) (h : instrument «rav-nahman-b-yitzhak» c t) (k : instrument «rav-nahman-b-yitzhak» d u) (a : t<u) : 10*t=u ∧ u-t=900 := by
  unfold instrument at *
  grind

end Talmud.InstrumentTones
