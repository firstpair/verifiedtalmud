import VerifiedTalmud.Catalog

namespace Talmud.DavidicHint
open Catalog
set_option autoImplicit false

def reading (p : Person) (k o d : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((k → o) ∧ (d → o))

theorem coexist (k o d : Prop) (x : reading «rabbi-elazar-b-pedat» k o d) (h : k ∧ d) : o ∧ ¬(k → ¬d) := by
  unfold reading at *
  grind

theorem distinction (k o : Prop) : (reading «rabbi-elazar-b-pedat» k o True ∧ reading «rabbi-elazar-b-pedat» k o False) ↔ o := by
  unfold reading at *
  grind

end Talmud.DavidicHint
