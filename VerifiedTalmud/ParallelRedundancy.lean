import VerifiedTalmud.Catalog

namespace Talmud.ParallelRedundancy
open Catalog
set_option autoImplicit false

def explanation (n s r : Prop) := ((r → n ∨ s) ∧ ¬n)

theorem reason (n s r : Prop) (x : explanation n s r) (a : r) : s ∧ ¬(r → n) := by
  unfold explanation at *
  grind

theorem limit : explanation False True True ∧ explanation False True False := by
  unfold explanation at *
  grind

end Talmud.ParallelRedundancy
