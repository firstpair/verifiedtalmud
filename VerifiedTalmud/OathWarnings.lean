import VerifiedTalmud.Catalog

namespace Talmud.OathWarnings
open Catalog
set_option autoImplicit false

def warnings (p : Person) (v f : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ ¬v ∧ ¬f) ∨ (p=«rabbi-elazar-b-pedat» ∧ v ∧ f)

theorem invariant (v f : Prop) (h : warnings «rabbi-yochanan-b-napacha» v f ∨ warnings «rabbi-elazar-b-pedat» v f) : (v ↔ f) ∧ (f ↔ warnings «rabbi-elazar-b-pedat» v f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold warnings at *
  grind

theorem exclusion (v f : Prop) : (¬warnings «rabbi-yochanan-b-napacha» v f ∧ ¬warnings «rabbi-elazar-b-pedat» v f) ↔ (v ↔ ¬f) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold warnings at *
  grind

end Talmud.OathWarnings
