import VerifiedTalmud.Catalog
/-! 59a:12–13. Encode the common rule of retaining the final side on top, while allowing either north or south as the last side. Order the western base before the remaining alternatives on exit, independently of the inner altar dispute. -/
namespace Talmud.TwoLocationRulesAtTheAltars
open Catalog

def paragraph12 : List String := ["דכ\"ע", "מיהא", "היכא", "דגמרן", "מתנות", "דקרנות", "התם", "יהיב", "על", "גגו", "מאי", "טעמא", "אמר", "קרא", "(ויקרא", "טז,", "יט)", "וטהרו", "וקדשו", "מקום", "שקדשו", "שם", "טיהרו"]
def paragraph13 : List String := ["שירי", "הדם", "היה", "שופך", "על", "יסוד", "מערבי", "של", "מזבח", "החיצון", "דאמר", "קרא", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דם", "הפר", "ישפוך", "וכי", "נפיק", "בההוא", "פגע", "ברישא"]

def words : List String := paragraph12 ++ paragraph13
abbrev topSide (lastNorth : Bool) := lastNorth
abbrev exitBases := ["west","other"]

theorem textualCase (n : Bool) :
    ((words.drop 2).take 8 = ["היכא", "דגמרן", "מתנות", "דקרנות", "התם", "יהיב", "על", "גגו"] ∧
     (words.drop 19).take 4 = ["מקום", "שקדשו", "שם", "טיהרו"]) ∧
    (topSide n = n ∧ topSide n ≠ topSide (!n)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    ((words.drop 27).take 6 = ["על", "יסוד", "מערבי", "של", "מזבח", "החיצון"] ∧
     (words.drop 43).take 5 = ["וכי", "נפיק", "בההוא", "פגע", "ברישא"]) ∧
    (exitBases.head? = some "west" ∧ exitBases.tail = ["other"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLocationRulesAtTheAltars
