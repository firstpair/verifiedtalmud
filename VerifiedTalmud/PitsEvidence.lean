import VerifiedTalmud.Catalog

namespace Talmud.PitsEvidence
open Catalog
set_option autoImplicit false

def compatible (p : Person) (a f : Prop) := p=«rav» ∧ (a → f)

theorem ambiguity (f : Prop) : (compatible «rav» True f ∧ compatible «rav» False f) ↔ f := by
  unfold compatible at *
  grind

theorem test (a f : Prop) (x : compatible «rav» a f) (h : ¬f) : ¬a ∧ ¬ compatible «rav» True f ∧ compatible «rav» a True := by
  unfold compatible at *
  grind

end Talmud.PitsEvidence
