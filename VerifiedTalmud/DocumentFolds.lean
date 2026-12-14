import VerifiedTalmud.Catalog

namespace Talmud.DocumentFolds
open Catalog
set_option autoImplicit false

def simplify (p : Person) (k s r : Prop) := p=«rabbi-hanina-b-gamliel» ∧ (k ∧ (r → s))

theorem split (k s : Prop) : (simplify «rabbi-hanina-b-gamliel» k s False ∧ ¬simplify «rabbi-hanina-b-gamliel» k s True) ↔ k ∧ ¬s := by
  unfold simplify at *
  grind

theorem consensus (k s : Prop) (h : s → k) : (simplify «rabbi-hanina-b-gamliel» k s True ↔ simplify «rabbi-hanina-b-gamliel» k s False) ↔ (k ↔ s) := by
  unfold simplify at *
  grind

end Talmud.DocumentFolds
