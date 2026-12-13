import VerifiedTalmud.Catalog

namespace Talmud.PartialObservance
open Catalog
set_option autoImplicit false

def reading (p : Person) (n c : Prop) := p=«rav-yosef-b-chiyya» ∧ ¬n ∨ p=«abaye» ∧ ¬n ∧ ¬c

theorem gap (n c : Prop) : reading «rav-yosef-b-chiyya» n c ∧ ¬reading «abaye» n c ↔ ¬n ∧ c := by
  have distinct : «rav-yosef-b-chiyya» ≠ «abaye» := by decide
  unfold reading at *
  grind

theorem decisive (n c : Prop) (x : reading «abaye» n c) : reading «rav-yosef-b-chiyya» n (¬c) ∧ ¬reading «abaye» n (¬c) := by
  have distinct : «rav-yosef-b-chiyya» ≠ «abaye» := by decide
  unfold reading at *
  grind

end Talmud.PartialObservance
