import VerifiedTalmud.Catalog

namespace Talmud.HezekiahResponse
open Catalog
set_option autoImplicit false

def appeal (p : Person) (a c r s : Prop) := p=«hezekiah» ∧ ((a ∧ c ∧ r → s))

theorem missing (a c r s : Prop) (x : appeal «hezekiah» a c r s) (y : ¬s) (z : a ∧ c) : ¬r := by
  unfold appeal at *
  grind

theorem converse (a c r : Prop) : (appeal «hezekiah» a c r True ∧ appeal «hezekiah» a c r False) ↔ ¬a ∨ ¬c ∨ ¬r := by
  unfold appeal at *
  grind

end Talmud.HezekiahResponse
