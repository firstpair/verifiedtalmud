import VerifiedTalmud.Catalog

namespace Talmud.LeaningFoot
open Catalog
set_option autoImplicit false

def compatible (p : Person) (l h f : Prop) := p=«amemar» ∧ (l ∧ (h → f))

theorem objection (l h f : Prop) (x : compatible «amemar» l h f) (a : h) : f ∧ ¬(l → ¬f) := by
  unfold compatible at *
  grind

theorem necessary (l f : Prop) : (compatible «amemar» l True f ∧ compatible «amemar» l False f) ↔ l ∧ f := by
  unfold compatible at *
  grind

end Talmud.LeaningFoot
