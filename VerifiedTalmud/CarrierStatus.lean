import VerifiedTalmud.Catalog

namespace Talmud.CarrierStatus
open Catalog
set_option autoImplicit false

def carrier (p : Person) (z i q : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬i ∧ (z ∧ q → i))

theorem inference (z i q : Prop) (h : carrier «rabbi-elazar-b-pedat» z i q) (u : q) : ¬z ∧ ¬carrier «rabbi-elazar-b-pedat» True i q := by
  unfold carrier at *
  grind

theorem qualification (q : Prop) : (carrier «rabbi-elazar-b-pedat» True False q ∧ carrier «rabbi-elazar-b-pedat» False False q) ↔ ¬q := by
  unfold carrier at *
  grind

end Talmud.CarrierStatus
