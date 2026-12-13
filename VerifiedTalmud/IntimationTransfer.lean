import VerifiedTalmud.Catalog

namespace Talmud.IntimationTransfer
open Catalog
set_option autoImplicit false

def sources (v n j : Prop) := ((v ∨ (j ∧ n)) ∧ (n ∨ (j ∧ v)))

theorem link (v n : Prop) : (sources v n True ∧ ¬sources v n False) ↔ ¬(v ↔ n) := by
  unfold sources at *
  grind

theorem reverse (v n j : Prop) (x : sources v n j) : sources n v j ∧ (v ∨ n) := by
  unfold sources at *
  grind

end Talmud.IntimationTransfer
