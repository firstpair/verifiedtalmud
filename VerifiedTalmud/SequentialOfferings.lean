import VerifiedTalmud.Catalog

namespace Talmud.SequentialOfferings
open Catalog
set_option autoImplicit false

def reports (p : Person) (g a c : Prop) := p=«rabbah-b-nachmani» ∧ ((g ∧ a → c) ∧ ¬c)

theorem conflict (g a c : Prop) (x : reports «rabbah-b-nachmani» g a c) : ¬(g ∧ a) ∧ (g → ¬a) := by
  unfold reports at *
  grind

theorem repairs (g a : Prop) : (reports «rabbah-b-nachmani» g a False ↔ ¬g ∨ ¬a) ∧ ¬reports «rabbah-b-nachmani» g a True := by
  unfold reports at *
  grind

end Talmud.SequentialOfferings
