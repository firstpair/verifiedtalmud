import VerifiedTalmud.Catalog

namespace Talmud.DiningStates
open Catalog
set_option autoImplicit false

def table (p : Person) (m f : Prop) := p=«rabbi-shimon-b-elazar» ∧ (m ∧ ¬f)

theorem direction (m f : Prop) (h : table «rabbi-shimon-b-elazar» m f) : ¬table «rabbi-shimon-b-elazar» f m ∧ ¬(m ↔ f) := by
  unfold table at *
  grind

theorem mixed (m f : Prop) : (table «rabbi-shimon-b-elazar» m f ∨ table «rabbi-shimon-b-elazar» f m) ↔ (m ↔ ¬f) := by
  unfold table at *
  grind

end Talmud.DiningStates
