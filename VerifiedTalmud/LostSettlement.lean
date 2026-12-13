import VerifiedTalmud.Catalog

namespace Talmud.LostSettlement
open Catalog
set_option autoImplicit false

def empty (p : Person) (d c : Prop) := p=«rav-nachman-b-yaakov» ∧ d ∧ c

theorem reprieve (d c : Prop) : ¬empty «rav-nachman-b-yaakov» d c ∧ d ↔ d ∧ ¬c := by
  unfold empty at *
  grind

theorem exhaust (d c : Prop) (x : empty «rav-nachman-b-yaakov» d c) : c ∧ ¬empty «rav-nachman-b-yaakov» False c ∧ ¬empty «rav-nachman-b-yaakov» d False := by
  unfold empty at *
  grind

end Talmud.LostSettlement
