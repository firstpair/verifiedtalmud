import VerifiedTalmud.Catalog

namespace Talmud.TailorCriteria
open Catalog
set_option autoImplicit false

def lay (p : Person) (needle seam : Prop) :=
  (p = «rabbi-yannai» ∧ ¬needle) ∨ (p = «rabbi-yose-b-chanina» ∧ ¬seam)

theorem agreement (n s : Prop) :
    (lay «rabbi-yannai» n s ↔ lay «rabbi-yose-b-chanina» n s) ↔ (n ↔ s) := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yose-b-chanina» := by decide
  unfold lay at *
  grind

theorem strict (n s : Prop) :
    (lay «rabbi-yannai» n s ∧ ¬lay «rabbi-yose-b-chanina» n s) ↔ s ∧ ¬n := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yose-b-chanina» := by decide
  unfold lay at *
  grind

end Talmud.TailorCriteria
