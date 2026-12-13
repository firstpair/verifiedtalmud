import VerifiedTalmud.Catalog

namespace Talmud.OrchardScope
open Catalog
set_option autoImplicit false

def town (p : Person) (g r : Prop) := p=«rabbi-akiva» ∧ (r ↔ g) ∨ p=«rabbi-yose-hagelili» ∧ ¬r

theorem common (g r : Prop) : (town «rabbi-akiva» g r ∧ town «rabbi-yose-hagelili» g r) ↔ ¬g ∧ ¬r := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold town at *
  grind

theorem permission (g r : Prop) (x : town «rabbi-akiva» g r ∨ town «rabbi-yose-hagelili» g r) (h : r) : g ∧ ¬town «rabbi-yose-hagelili» g r := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  unfold town at *
  grind

end Talmud.OrchardScope
