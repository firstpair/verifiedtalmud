import VerifiedTalmud.Catalog

namespace Talmud.CommonEruv
open Catalog
set_option autoImplicit false

def courts (j i o : Prop) := ((o ↔ ¬j ∧ ¬i))

theorem source (j i : Prop) : (courts j i True ∧ courts True i False) ↔ ¬j ∧ ¬i := by
  unfold courts at *
  grind

theorem placement (i o : Prop) : (courts True i o ∧ courts False i o) ↔ i ∧ ¬o := by
  unfold courts at *
  grind

end Talmud.CommonEruv
