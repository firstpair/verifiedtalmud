import VerifiedTalmud.Catalog

namespace Talmud.ConflictingProscription
open Catalog
set_option autoImplicit false

def reports (p : Person) (h a r : Prop) := p=«rav-huna» ∧ ((h → ¬r) ∧ (a → r))

theorem exclusive (h a r : Prop) (x : reports «rav-huna» h a r) (y : h ∨ a) : (h ↔ ¬a) ∧ (a ↔ r) := by
  unfold reports at *
  grind

theorem priority (a r : Prop) (x : reports «rav-huna» True a r) : ¬r ∧ ¬a ∧ reports «rav-huna» False True (¬r) := by
  unfold reports at *
  grind

end Talmud.ConflictingProscription
