import VerifiedTalmud.Catalog

namespace Talmud.PlanedTimber
open Catalog
set_option autoImplicit false

def payment (p : Person) (h s : Prop) := p=«rabbi-elazar-b-pedat» ∧ (h ∨ s)

theorem dispute (s : Prop) : (payment «rabbi-elazar-b-pedat» True s ∧ ¬payment «rabbi-elazar-b-pedat» False s) ↔ ¬s := by
  unfold payment at *
  grind

theorem change (h s : Prop) : (¬payment «rabbi-elazar-b-pedat» h s ∧ payment «rabbi-elazar-b-pedat» h True) ↔ ¬h ∧ ¬s := by
  unfold payment at *
  grind

end Talmud.PlanedTimber
