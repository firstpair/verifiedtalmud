import VerifiedTalmud.Catalog

namespace Talmud.PriestlyToday
open Catalog
set_option autoImplicit false

def classification (p : Person) (o d r : Prop) := p=«rav-yosef-b-chiyya» ∧ (o → ¬r) ∧ (¬o ∧ d → r)

theorem timing (o r : Prop) (a : classification «rav-yosef-b-chiyya» o True r) : (r ↔ ¬o) ∧ ¬classification «rav-yosef-b-chiyya» (¬o) True r := by
  unfold classification at *
  by_cases o <;> grind

theorem limit (o d : Prop) : (classification «rav-yosef-b-chiyya» o d True ∧ classification «rav-yosef-b-chiyya» o d False) ↔ ¬o ∧ ¬d := by
  unfold classification at *
  grind

end Talmud.PriestlyToday
