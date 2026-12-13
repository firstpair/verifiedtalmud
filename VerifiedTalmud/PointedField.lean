import VerifiedTalmud.Catalog

namespace Talmud.PointedField
open Catalog
set_option autoImplicit false

def judgment (p : Person) (d l : Prop) := (p=«rav» ∧ (l ↔ d)) ∨ (p=«rabbi-elazar-b-pedat» ∧ l)

theorem gap (d : Prop) : (judgment «rabbi-elazar-b-pedat» d True ∧ judgment «rav» d False) ↔ ¬d := by
  have distinct : «rav» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold judgment at *
  grind

theorem agreement (d l : Prop) (x : judgment «rav» d l) : judgment «rabbi-elazar-b-pedat» d l ↔ d := by
  have distinct : «rav» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold judgment at *
  grind

end Talmud.PointedField
