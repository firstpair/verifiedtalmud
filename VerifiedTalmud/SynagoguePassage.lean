import VerifiedTalmud.Catalog

namespace Talmud.SynagoguePassage
open Catalog
set_option autoImplicit false

def grounds (p : Person) (w r : Prop) := p=«rabbi-abahu» ∧ w ∨ p=«rav-huna» ∧ r

theorem separate (w r : Prop) : (grounds «rabbi-abahu» w r ↔ ¬grounds «rav-huna» w r) ↔ (w ↔ ¬r) := by
  have distinct : «rabbi-abahu» ≠ «rav-huna» := by decide
  unfold grounds at *
  grind

theorem overlap (w r : Prop) (x : grounds «rav-huna» w r ∨ grounds «rabbi-abahu» w r) : (grounds «rav-huna» w r ↔ grounds «rabbi-abahu» w r) ↔ w ∧ r := by
  have distinct : «rabbi-abahu» ≠ «rav-huna» := by decide
  unfold grounds at *
  grind

end Talmud.SynagoguePassage
