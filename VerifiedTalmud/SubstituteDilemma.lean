import VerifiedTalmud.Catalog

namespace Talmud.SubstituteDilemma
open Catalog
set_option autoImplicit false

def liability (p : Person) (r a s : Prop) := p=«abaye» ∧ (s ∧ (r → a))

theorem divide (a s : Prop) : (liability «abaye» False a s ∧ ¬liability «abaye» True a s) ↔ s ∧ ¬a := by
  unfold liability at *
  grind

theorem parallel (r : Prop) : (liability «abaye» r False True ↔ ¬r) ∧ liability «abaye» r True True := by
  unfold liability at *
  grind

end Talmud.SubstituteDilemma
