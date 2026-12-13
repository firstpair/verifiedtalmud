import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 11a:24. Judah requires two remaining pinches of frankincense and Shimon accepts one.
MODEL: Track loss from an initially sufficient quantity in whole pinches. Test only the stated minimum.
-/
namespace Talmud.RemainingPinches
open Catalog

def enough (v : Person) (start lost : Nat) :=
  (if v=«rabbi-yehudah-b-ilai» then 2 else 1)≤start-lost

theorem threshold (n k : Nat) :
    enough «shimon-bar-yochai» n k ∧ ¬enough «rabbi-yehudah-b-ilai» n k ↔ n=k+1 := by
  simp [enough,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»]; omega

theorem offset (n k : Nat) :
    enough «rabbi-yehudah-b-ilai» (n+1) k ↔ enough «shimon-bar-yochai» n k := by
  simp [enough,«shimon-bar-yochai»,«rabbi-yehudah-b-ilai»]; omega

end Talmud.RemainingPinches
