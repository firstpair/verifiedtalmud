import VerifiedTalmud.Catalog

namespace Talmud.AppreciatingRemainder
open Catalog
set_option autoImplicit false

def pursue (p : Person) (first extant : Prop) :=
  p = «rav-pappa» ∧ first ∧ extant

theorem version (e : Prop) :
    (pursue «rav-pappa» True e ↔ pursue «rav-pappa» False e) ↔ ¬e := by
  unfold pursue at *
  grind

theorem bundle (unit each : Nat) (pos : 0 < unit) (depreciation : 3*each=2*unit) :
    each < unit ∧ unit ≤ each+each ∧ ¬pursue «rav-pappa» False True := by
  unfold pursue at *
  grind

end Talmud.AppreciatingRemainder
