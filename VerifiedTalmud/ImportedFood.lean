import VerifiedTalmud.Catalog

namespace Talmud.ImportedFood
open Catalog
set_option autoImplicit false

def waste (p : Person) (m a w : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (¬m ∧ (w → m ∨ a))

theorem alternative (m a w : Prop) (x : waste «rabbi-yishmael-b-elisha» m a w) (y : w) : a ∧ ¬m := by
  unfold waste at *
  grind

theorem test (m a : Prop) (x : waste «rabbi-yishmael-b-elisha» m a False) : ¬waste «rabbi-yishmael-b-elisha» m a True ↔ ¬a := by
  unfold waste at *
  grind

end Talmud.ImportedFood
