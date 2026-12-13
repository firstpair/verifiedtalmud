import VerifiedTalmud.Catalog

namespace Talmud.NisanAlternatives
open Catalog
set_option autoImplicit false

def permits (p : Person) (strict liberal needed begun : Prop) :=
  p = «rabbi-meir» ∧ ((begun ∧ (¬strict ∨ needed)) ∨ (liberal ∧ needed))

theorem smallItem (strict liberal : Prop) :
    ¬permits «rabbi-meir» strict liberal True False ↔ ¬liberal := by
  simp [permits]

theorem twoTests (strict liberal : Prop) :
    (¬permits «rabbi-meir» strict liberal True False ∧ permits «rabbi-meir» strict liberal False True) ↔
    ¬strict ∧ ¬liberal := by
  simp [permits, and_comm]

end Talmud.NisanAlternatives
