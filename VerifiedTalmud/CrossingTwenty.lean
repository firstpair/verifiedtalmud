import VerifiedTalmud.Catalog

namespace Talmud.CrossingTwenty
open Catalog
set_option autoImplicit false

def explanation (p : Person) (reminder rabbinic : Prop) (first : Prop) :=
  p = «rabbah-b-nachmani» ∧ ((first ∧ reminder) ∨ (¬first ∧ rabbinic))

theorem agreement (m r : Prop) :
    (explanation «rabbah-b-nachmani» m r True ↔ explanation «rabbah-b-nachmani» m r False) ↔
    (m ↔ r) := by
  unfold explanation at *
  grind

theorem separation (m r : Prop) :
    (explanation «rabbah-b-nachmani» m r True ∧ ¬explanation «rabbah-b-nachmani» m r False) ↔
    m ∧ ¬r := by
  unfold explanation at *
  grind

end Talmud.CrossingTwenty
