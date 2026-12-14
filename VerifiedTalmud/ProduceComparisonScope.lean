import VerifiedTalmud.Catalog

namespace Talmud.ProduceComparisonScope
open Catalog
set_option autoImplicit false

def comparison (p : Person) (d t e : Prop) := p=«shimon-bar-yochai» ∧ ((d → ¬e) ∧ (t → e))

theorem incompatible (d t e : Prop) (x : comparison «shimon-bar-yochai» d t e) : ¬(d ∧ t) ∧ (t → ¬d) := by
  unfold comparison at *
  grind

theorem asymmetry (d t : Prop) : (comparison «shimon-bar-yochai» d t True ↔ ¬d) ∧ (comparison «shimon-bar-yochai» d t False ↔ ¬t) := by
  unfold comparison at *
  grind

end Talmud.ProduceComparisonScope
