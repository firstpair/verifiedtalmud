import VerifiedTalmud.Catalog

namespace Talmud.CrowdedRows
open Catalog
set_option autoImplicit false

def clear (p : Person) (gap : Nat) (ignoreMiddle : Prop) :=
  4 ≤ gap ∨ (p ≠ «shimon-bar-yochai» ∧ ignoreMiddle ∧ 4 ≤ 2*gap)

theorem gap (d : Nat) (q : Person) (sages : q ≠ «shimon-bar-yochai») :
    clear q d True ∧ ¬clear «shimon-bar-yochai» d True ↔ 2 ≤ d ∧ d < 4 := by
  unfold clear at *
  grind

theorem tooClose (d : Nat) (q : Person) (sages : q ≠ «shimon-bar-yochai») :
    ¬clear q d True ↔ d < 2 := by
  unfold clear at *
  grind

end Talmud.CrowdedRows
