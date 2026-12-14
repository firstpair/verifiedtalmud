import VerifiedTalmud.Catalog

namespace Talmud.DeedOrEvidence
open Catalog
set_option autoImplicit false

def instrument (p : Person) (d e r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((e ↔ ¬d) ∧ (r ↔ ¬e))

theorem ambiguity (d e r : Prop) (x : instrument «rabbi-yehudah-b-ilai» d e r) : (r ↔ d) ∧ (¬r → e) := by
  unfold instrument at *
  grind

theorem insertion (e r a b : Prop) (h : instrument «rabbi-yehudah-b-ilai» False e r) (k : instrument «rabbi-yehudah-b-ilai» True a b) : e ∧ ¬a ∧ ¬r ∧ b := by
  unfold instrument at *
  grind

end Talmud.DeedOrEvidence
