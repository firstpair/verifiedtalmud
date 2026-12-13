import VerifiedTalmud.Catalog

namespace Talmud.AmenUses
open Catalog
set_option autoImplicit false

def uses (p : Person) (o a c : Prop) := p=«rabbi-yose-b-chanina» ∧ (o ∨ a ∨ c)

theorem remaining (o a c : Prop) (h : uses «rabbi-yose-b-chanina» o a c) (n : ¬o) : (¬a → c) ∧ (¬c → a) := by
  unfold uses at *
  grind

theorem notOath : uses «rabbi-yose-b-chanina» False True False ∧ uses «rabbi-yose-b-chanina» False False True ∧ ¬uses «rabbi-yose-b-chanina» False False False := by
  unfold uses at *
  grind

end Talmud.AmenUses
