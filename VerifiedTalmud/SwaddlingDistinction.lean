import VerifiedTalmud.Catalog

namespace Talmud.SwaddlingDistinction
open Catalog
set_option autoImplicit false

def reading (p : Person) (s b a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → a) ∧ (b → ¬a))

theorem incompatible (s b a : Prop) (x : reading «rabbi-yochanan-b-napacha» s b a) : ¬(s ∧ b) ∧ (s → ¬b) := by
  unfold reading at *
  grind

theorem limits : reading «rabbi-yochanan-b-napacha» False False True ∧ reading «rabbi-yochanan-b-napacha» False False False := by
  unfold reading at *
  grind

end Talmud.SwaddlingDistinction
