import VerifiedTalmud.Catalog

namespace Talmud.MinorityWindow
open Catalog
set_option autoImplicit false

def status (t d m : Nat) := (t<m ∧ m≤d)

theorem delay (t d m : Nat) (x : status t d m) : t<d ∧ d-t=(m-t)+(d-m) := by
  unfold status at *
  grind

theorem earliest (t d m : Nat) (x : status t d m) : (d-t=m-t ↔ d=m) ∧ ¬status t t m := by
  unfold status at *
  grind

end Talmud.MinorityWindow
