import VerifiedTalmud.Catalog

namespace Talmud.NearbyTeacher
open Catalog
set_option autoImplicit false

def objection (p : Person) (k s r : Prop) := p=«abaye» ∧ (k ∧ ¬s ∧ ¬r)

theorem failure (k s r : Prop) (h : objection «abaye» k s r) : ¬(k → s) ∧ ¬(¬r → s) := by
  unfold objection at *
  grind

theorem exceptional (k s r : Prop) (h : objection «abaye» k s r) (d : Prop) (rule : k ∧ ¬r ∧ ¬d → s) : d ∧ ¬(d → r) := by
  unfold objection at *
  grind

end Talmud.NearbyTeacher
