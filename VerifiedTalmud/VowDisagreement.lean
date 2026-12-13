import VerifiedTalmud.Catalog

namespace Talmud.VowDisagreement
open Catalog
set_option autoImplicit false

def caseRecord (p : Person) (y a r : Prop) := p=«rabbi-haggai» ∧ (¬y ∧ a ∧ (r ↔ a))

theorem discrepancy (y a r : Prop) (x : caseRecord «rabbi-haggai» y a r) : r ∧ ¬(y ↔ r) := by
  unfold caseRecord at *
  grind

theorem selection (y a r : Prop) (x : caseRecord «rabbi-haggai» y a r) (s : Prop) : ((s ∧ (r ↔ y)) ∨ (¬s ∧ (r ↔ a))) ↔ ¬s := by
  unfold caseRecord at *
  grind

end Talmud.VowDisagreement
