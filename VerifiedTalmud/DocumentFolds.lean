import VerifiedTalmud.Catalog

namespace Talmud.DocumentFolds
open Catalog
set_option autoImplicit false

def simplify (p : Person) (k s r : Prop) := p=«rabbi-hananiah-b-gamaliel» ∧ (k ∧ (r → s))

theorem split (k s : Prop) : (simplify «rabbi-hananiah-b-gamaliel» k s False ∧ ¬simplify «rabbi-hananiah-b-gamaliel» k s True) ↔ k ∧ ¬s := by
  unfold simplify at *
  grind

theorem consensus (k s : Prop) (h : s → k) : (simplify «rabbi-hananiah-b-gamaliel» k s True ↔ simplify «rabbi-hananiah-b-gamaliel» k s False) ↔ (k ↔ s) := by
  unfold simplify at *
  grind

end Talmud.DocumentFolds
