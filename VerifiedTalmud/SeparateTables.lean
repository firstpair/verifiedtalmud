import VerifiedTalmud.Catalog

namespace Talmud.SeparateTables
open Catalog
set_option autoImplicit false

def blocked (p : Person) (s : Prop) := p=«rav-yosef-b-chiyya» ∨ p=«rava» ∧ ¬s

theorem decideCase (s : Prop) : blocked «rav-yosef-b-chiyya» s ∧ ¬blocked «rava» s ↔ s := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rava» := by decide
  unfold blocked at *
  grind

theorem persistent (p : Person) : blocked p True ∧ blocked p False ↔ p=«rav-yosef-b-chiyya» := by
  have distinct : «rav-yosef-b-chiyya» ≠ «rava» := by decide
  unfold blocked at *
  grind

end Talmud.SeparateTables
