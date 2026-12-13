import VerifiedTalmud.Catalog

namespace Talmud.SubstituteLiability
open Catalog
set_option autoImplicit false

def nameCase (p : Person) (n s : Prop) := p=«rabbi-meir» ∧ (n ∨ s)

theorem gap (n s : Prop) : (nameCase «rabbi-meir» n s ∧ ¬n) ↔ s ∧ ¬n := by
  unfold nameCase at *
  grind

theorem robust (n : Prop) : (nameCase «rabbi-meir» n True ↔ nameCase «rabbi-meir» n False) ↔ n := by
  unfold nameCase at *
  grind

end Talmud.SubstituteLiability
