import VerifiedTalmud.Catalog

namespace Talmud.TravelBlessing
open Catalog
set_option autoImplicit false

def inference (p : Person) (a b : Prop) := p=«rabbi-elazar-b-pedat» ∧ (a → ¬b)

theorem reassure (a b : Prop) (x : inference «rabbi-elazar-b-pedat» a b) (h : b) : ¬a ∧ ¬(b → a) := by
  unfold inference at *
  grind

theorem asymmetry (b : Prop) : (inference «rabbi-elazar-b-pedat» True b ∧ inference «rabbi-elazar-b-pedat» False b) ↔ ¬b := by
  unfold inference at *
  grind

end Talmud.TravelBlessing
