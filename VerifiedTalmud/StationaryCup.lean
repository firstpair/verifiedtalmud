import VerifiedTalmud.Catalog

namespace Talmud.StationaryCup
open Catalog
set_option autoImplicit false

def verdict (p : Person) (o i y s : Prop) := p=«rabbi-yose-hagelili» ∧ ((o ↔ ¬i) ∧ (y ↔ o ∨ i) ∧ (s ↔ o))

theorem disagreement (o i y s : Prop) (x : verdict «rabbi-yose-hagelili» o i y s) : (y ∧ ¬s) ↔ i := by
  unfold verdict at *
  grind

theorem reverse (o i y s : Prop) (x : verdict «rabbi-yose-hagelili» o i y s) : verdict «rabbi-yose-hagelili» i o y (¬s) := by
  unfold verdict at *
  grind

end Talmud.StationaryCup
