import VerifiedTalmud.Catalog

namespace Talmud.EscortPairs
open Catalog
set_option autoImplicit false

/- Concurrent trips, with no scholar assigned to two groups. -/
def enough (p : Person) (trustedTrips ordinaryTrips available : Nat) :=
  2 * ordinaryTrips + (if p = «rabbi-yehudah-b-ilai» then 0 else 2 * trustedTrips) ≤ available

theorem saving (a b n : Nat) :
    enough «rabbi-yehudah-b-ilai» a b n ∧ ¬(2 * (a+b) ≤ n) ↔
    2*b ≤ n ∧ n-2*b < 2*a := by
  simp [enough]
  omega

theorem slack (a b n : Nat) (h : enough «rabbi-yehudah-b-ilai» a b n) :
    enough «rabbi-yehudah-b-ilai» a (b+1) n ↔ 2 ≤ n-2*b := by
  simp [enough]
  omega

end Talmud.EscortPairs
