import VerifiedTalmud.Catalog

namespace Talmud.UniversalAudience
open Catalog
set_option autoImplicit false

def firstClause (p : Person) (w e : Prop) := (p=«abaye» ∧ w ∧ e) ∨ (p=«rava» ∧ e)

theorem boundary (w e : Prop) : ¬(firstClause «abaye» w e ↔ firstClause «rava» w e) ↔ ¬w ∧ e := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold firstClause at *
  grind

theorem exclusive (w e : Prop) : ((firstClause «abaye» w e → w) ∧ ¬(firstClause «rava» w e → w)) ↔ firstClause «rava» w e ∧ ¬firstClause «abaye» w e := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold firstClause at *
  grind

end Talmud.UniversalAudience
