import VerifiedTalmud.Catalog

namespace Talmud.WaivingThePair
open Catalog
set_option autoImplicit false

def exchange (p : Person) (d m a : Prop) := p=«rav» ∧ (d → ¬m ∧ ¬a)

theorem incomplete (d m a : Prop) (x : exchange «rav» d m a) (h : m ∨ a) : ¬d := by
  unfold exchange at *
  grind

theorem converse (m a : Prop) : (exchange «rav» True m a ∧ exchange «rav» False m a) ↔ ¬m ∧ ¬a := by
  unfold exchange at *
  grind

end Talmud.WaivingThePair
