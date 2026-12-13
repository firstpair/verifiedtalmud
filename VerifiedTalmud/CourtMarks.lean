import VerifiedTalmud.Catalog

namespace Talmud.CourtMarks
open Catalog
set_option autoImplicit false

def torn (p : Person) (s d t x y : Prop) := p=«rav-yehudah-b-yechezkel» ∧ s ∧ d ∧ t ∨ p=«abaye» ∧ x ∧ y

theorem locations (s d t x y : Prop) : torn «rav-yehudah-b-yechezkel» s d t x y ∧ ¬torn «abaye» s d t x y ↔ s ∧ d ∧ t ∧ (¬x ∨ ¬y) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «abaye» := by decide
  unfold torn at *
  grind

theorem directions (s d t x y : Prop) : torn «abaye» s d t x y ∧ ¬torn «rav-yehudah-b-yechezkel» s d t x y ↔ x ∧ y ∧ (¬s ∨ ¬d ∨ ¬t) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «abaye» := by decide
  unfold torn at *
  grind

end Talmud.CourtMarks
