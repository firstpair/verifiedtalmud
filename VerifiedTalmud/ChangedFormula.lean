import VerifiedTalmud.Catalog

namespace Talmud.ChangedFormula
open Catalog
set_option autoImplicit false

def objection (p : Person) (a w : Prop) := p=«yerovam-(son-of-nebat)» ∧ (a ∧ ¬w)

theorem counter (a w : Prop) (h : objection «yerovam-(son-of-nebat)» a w) : ¬(a → w) ∧ ¬(a ↔ w) := by
  unfold objection at *
  grind

theorem repair (a w d : Prop) (h : objection «yerovam-(son-of-nebat)» a w) : ((a ∧ d → w) ↔ ¬d) := by
  unfold objection at *
  grind

end Talmud.ChangedFormula
