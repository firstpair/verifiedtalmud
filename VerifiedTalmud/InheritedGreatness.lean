import VerifiedTalmud.Catalog

namespace Talmud.InheritedGreatness
open Catalog
set_option autoImplicit false

def greatness (p : Person) (g a h : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((g → a) ∧ (h → ¬a))

theorem limit (g a h : Prop) (x : greatness «rabbi-elazar-b-pedat» g a h) : (g → ¬h) ∧ (h → ¬g) := by
  unfold greatness at *
  grind

theorem exception (a h : Prop) : (greatness «rabbi-elazar-b-pedat» False a h ∧ ¬greatness «rabbi-elazar-b-pedat» True a h) ↔ ¬a := by
  unfold greatness at *
  grind

end Talmud.InheritedGreatness
