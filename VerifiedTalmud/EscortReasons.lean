import VerifiedTalmud.EscortPairs
import VerifiedTalmud.Catalog

namespace Talmud.EscortReasons
open Catalog
set_option autoImplicit false

/- Compare the proposed traveling-party condition with the witness reply. -/
def road (p : Person) (others escorts : Nat) :=
  p = «rav» ∧ 3 ≤ 1 + others + escorts

theorem mismatch (n e : Nat) :
    road «rav» n e ∧ ¬(2 ≤ e) ↔ e < 2 ∧ 2-e ≤ n := by
  simp [road]
  omega

theorem original (e : Nat) :
    road «rav» 0 e ↔ EscortPairs.enough «rabbi-yehudah-b-ilai» 0 1 e := by
  simp [road,EscortPairs.enough]
  omega

end Talmud.EscortReasons
