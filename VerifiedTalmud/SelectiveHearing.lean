import VerifiedTalmud.Catalog

namespace Talmud.SelectiveHearing
open Catalog
set_option autoImplicit false

def hearing (p : Person) (q : Person) (j i b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ q=«ilfa» ∧ (j ↔ ¬i) ∧ (b → ¬i)

theorem inference (j i b : Prop) (x : hearing «rabbi-yochanan-b-napacha» «ilfa» j i b) (h : b) : j ∧ ¬i := by

  unfold hearing at *
  grind

theorem limit (b : Prop) : (hearing «rabbi-yochanan-b-napacha» «ilfa» True False b ∧ hearing «rabbi-yochanan-b-napacha» «ilfa» False True b) ↔ ¬b := by

  unfold hearing at *
  grind

end Talmud.SelectiveHearing
