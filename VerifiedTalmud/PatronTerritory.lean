import VerifiedTalmud.Catalog

namespace Talmud.PatronTerritory
open Catalog
set_option autoImplicit false

def rescues (p : Person) (l s : Prop) := p=«rabbi-elazar-b-pedat» ∧ (l ∧ s)

theorem limit (l s : Prop) (x : l) : (¬rescues «rabbi-elazar-b-pedat» l s ↔ ¬s) := by
  unfold rescues at *
  grind

theorem noDivision (l s : Prop) (h : rescues «rabbi-elazar-b-pedat» l s) : ¬(l → ¬s) ∧ ¬(s → ¬l) := by
  unfold rescues at *
  grind

end Talmud.PatronTerritory
