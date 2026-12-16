import VerifiedTalmud.Catalog
/-! 5a:6. Number days from Sunday. Both alternatives keep the wedding on Wednesday. The second field denotes consummation. The concern is that the husband might abandon his intended complaint overnight. The question leaves both alternatives open. -/
namespace Talmud.AWednesdayWeddingAndTheCourtSession
open Catalog

def words : List String := ["איבעיא", "להו", "בתולה", "נשאת", "ברביעי", "ונבעלת", "ברביעי", "ולא", "חיישינן", "לאיקרורי", "דעתא", "או", "דלמא", "בתולה", "נשאת", "ברביעי", "ונבעלת", "בחמישי", "דחיישינן", "לאיקרורי", "דעתא"]

abbrev schedule632 (concern : Bool) := (4,if concern then 5 else 4)

theorem textualCase (c : Bool) :
    ((words.drop 2).take 9 = ["בתולה", "נשאת", "ברביעי", "ונבעלת", "ברביעי", "ולא", "חיישינן", "לאיקרורי", "דעתא"]) ∧
    ((schedule632 c).1 = 4) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 11).take 10 = ["או", "דלמא", "בתולה", "נשאת", "ברביעי", "ונבעלת", "בחמישי", "דחיישינן", "לאיקרורי", "דעתא"]) ∧
    (5 - (schedule632 c).2 = 0 ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AWednesdayWeddingAndTheCourtSession
