import VerifiedTalmud.Catalog
/-! 5a:8–9. Methods: 0 slaughter, 1 pinching. Pinching is forbidden for an ordinary bird, but a consecrated bird is killed by pinching; a meal offering has no such case. The flag marks a meal offering. Meal offerings need a service vessel, waving and bringing near: three rites birds lack. -/
namespace Talmud.BirdOfferingsAndMealOfferingsCompared
open Catalog

def paragraph8 : List String := ["והותרו", "מכלל", "איסורן", "בקודש", "משא\"כ", "במנחות"]
def paragraph9 : List String := ["ויש", "במנחות", "שהמנחות", "טעונות", "כלי", "ותנופה", "והגשה", "וישנן", "בציבור", "כביחיד", "מה", "שאין", "כן", "בעופות"]

def words : List String := paragraph8 ++ paragraph9
abbrev killBy (bird consecrated : Bool) : Nat := if bird && consecrated then 1 else 0
abbrev mealRites (meal : Bool) : Nat := if meal then 3 else 0

theorem textualCase  :
    ((words.drop 0).take 4 = ["והותרו", "מכלל", "איסורן", "בקודש"]) ∧
    (killBy true true = 1 ∧ killBy true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["שהמנחות", "טעונות", "כלי", "ותנופה", "והגשה"]) ∧
    (mealRites true = 3 ∧ mealRites false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdOfferingsAndMealOfferingsCompared
