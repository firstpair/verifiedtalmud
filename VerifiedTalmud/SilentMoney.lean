import VerifiedTalmud.Catalog

namespace Talmud.SilentMoney
open Catalog
set_option autoImplicit false

def consent (p : Person) (t a : Prop) := p=«rava» ∧ (t ∨ a)

theorem later (t a : Prop) : consent «rava» t a ∧ ¬t ↔ a ∧ ¬t := by
  unfold consent at *
  grind

theorem contrast (a : Prop) : consent «rava» True a ∧ ¬consent «rava» False a ↔ ¬a := by
  unfold consent at *
  grind

end Talmud.SilentMoney
