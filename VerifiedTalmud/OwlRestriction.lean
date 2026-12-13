import VerifiedTalmud.Catalog

namespace Talmud.OwlRestriction
open Catalog
set_option autoImplicit false

def eyes (p : Person) (o f r : Prop) := p=«rabbi-yannai» ∧ ((r → f) ∧ (o ↔ r))

theorem exception (o f r : Prop) (h : eyes «rabbi-yannai» o f r) (k : ¬f) : ¬o ∧ ¬r := by
  unfold eyes at *
  grind

theorem necessity (o f : Prop) : (∃ r : Prop, eyes «rabbi-yannai» o f r) ↔ (o → f) := by
  unfold eyes
  constructor
  · rintro ⟨r,h⟩
    grind
  · exact fun h => ⟨o,by grind⟩

end Talmud.OwlRestriction
