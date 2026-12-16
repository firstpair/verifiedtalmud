import VerifiedTalmud.Catalog
/-! 43b:13–14. Take the permitted case of two widows of different brothers. Resolving one household still leaves another for the surviving eldest brother. Either specified resolution releases the co-wife from the same household. The number of women alone does not determine how many households remain. -/
namespace Talmud.CountingHouseholdsInTheLevirateCases
open Catalog

def paragraph13 : List String := ["מתני׳", "ארבעה", "אחין", "נשואין", "ארבע", "נשים", "ומתו", "אם", "רצה", "הגדול", "שבהם", "לייבם", "את", "כולן", "הרשות", "בידו"]
def paragraph14 : List String := ["מי", "שהיה", "נשוי", "לשתי", "נשים", "ומת", "ביאתה", "או", "חליצתה", "של", "אחת", "מהן", "פוטרת", "צרתה"]

def words : List String := paragraph13 ++ paragraph14
abbrev houses125 (distinctHomes : Bool) := if distinctHomes then 2 else 1
abbrev left125 (distinctHomes : Bool) := houses125 distinctHomes - 1

theorem textualCase  :
    ((words.drop 1).take 6 = ["ארבעה", "אחין", "נשואין", "ארבע", "נשים", "ומתו"] ∧
     (words.drop 7).take 9 = ["אם", "רצה", "הגדול", "שבהם", "לייבם", "את", "כולן", "הרשות", "בידו"]) ∧
    (left125 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 16).take 6 = ["מי", "שהיה", "נשוי", "לשתי", "נשים", "ומת"] ∧
     (words.drop 22).take 8 = ["ביאתה", "או", "חליצתה", "של", "אחת", "מהן", "פוטרת", "צרתה"]) ∧
    (left125 d = 0 ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CountingHouseholdsInTheLevirateCases
