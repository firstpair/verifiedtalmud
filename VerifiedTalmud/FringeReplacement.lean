import VerifiedTalmud.Catalog

namespace Talmud.FringeReplacement
open Catalog
set_option autoImplicit false

def objection (p : Person) (i a b : Prop) := p=«rav-pappa» ∧ ((i → a) ∧ (¬i → a ∧ ¬b))

theorem limit (i a b : Prop) (x : objection «rav-pappa» i a b) : a ∧ (b → i) := by
  unfold objection at *
  grind

theorem contrast : objection «rav-pappa» False True False ∧ objection «rav-pappa» True True True ∧ ¬objection «rav-pappa» False True True := by
  unfold objection at *
  grind

end Talmud.FringeReplacement
