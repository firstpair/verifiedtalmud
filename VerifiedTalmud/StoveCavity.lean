import VerifiedTalmud.Catalog

namespace Talmud.StoveCavity
open Catalog
set_option autoImplicit false

def compatible (p : Person) (a d o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → d) ∧ (o → ¬d))

theorem opposition (a d o : Prop) (x : compatible «rabbi-yochanan-b-napacha» a d o) (y : a ∨ o) : (a ↔ d) ∧ (o ↔ ¬d) := by
  unfold compatible at *
  grind

theorem distinction (d : Prop) : ¬compatible «rabbi-yochanan-b-napacha» True d True ∧ (compatible «rabbi-yochanan-b-napacha» True d False ↔ compatible «rabbi-yochanan-b-napacha» False (¬d) True) := by
  unfold compatible at *
  grind

end Talmud.StoveCavity
