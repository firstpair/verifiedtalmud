import VerifiedTalmud.Catalog
/-! 99a:1. The reported capacity on each side permits two priests to place bread and two to remove it. Count available standing places rather than cubits. With exactly four places, the teams can occupy opposite sides only with an even distribution. -/
namespace Talmud.RoomOnEitherSideOfTheTable
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "צפון", "ודרום", "שפיר"]

abbrev room723 (east west : Nat) := 2 ≤ east ∧ 2 ≤ west

theorem textualCase (e w : Nat) :
    ((words.drop 0).take 6 = ["בשלמא", "למאן", "דאמר", "צפון", "ודרום", "שפיר"]) ∧
    (room723 e w → 4 ≤ e + w) := by
  refine ⟨by decide, ?_⟩
  unfold room723
  omega

theorem consequence (e w : Nat) :
    ((words.drop 3).take 3 = ["צפון", "ודרום", "שפיר"]) ∧
    (e + w = 4 → (room723 e w ↔ e = 2 ∧ w = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold room723
  omega

end Talmud.RoomOnEitherSideOfTheTable
