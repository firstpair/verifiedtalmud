import VerifiedTalmud.Catalog

namespace Talmud.OutdoorRite
open Catalog
set_option autoImplicit false

def special (p : Person) (o e : Prop) := p=«rav-pappa» ∧ o ∧ e

theorem limit (o e : Prop) : e ∧ ¬special «rav-pappa» o e ↔ e ∧ ¬o := by
  unfold special at *
  grind

theorem contrast (e : Prop) : special «rav-pappa» True e ∧ ¬special «rav-pappa» False e ↔ e := by
  unfold special at *
  grind

end Talmud.OutdoorRite
