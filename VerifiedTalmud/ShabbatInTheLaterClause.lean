import VerifiedTalmud.Catalog
/-! 70a:16–17. Fix the later clause on the fourteenth falling on Shabbat. Test the proposal that the opening also addresses that day. Accept for this inference that the later clause distinguishes Shabbat from the opening case. -/
namespace Talmud.ShabbatInTheLaterClause
open Catalog

def paragraph16 : List String := ["לא", "לעולם", "רבנן", "וכגון", "שבא", "בשבת"]
def paragraph17 : List String := ["והא", "מדקתני", "סיפא", "חל", "ארבעה", "עשר", "להיות", "בשבת", "שוחט", "בה", "מיד", "ובחמשה", "עשר", "שוחט", "בה", "מיד", "נמצאת", "קופיץ", "קשורה", "לסכין", "הרי", "היא", "כסכין", "מכלל", "דרישא", "לאו", "בשבת", "עסקינן"]

def words : List String := paragraph16 ++ paragraph17
abbrev compatible (openingShabbat distinctCases : Bool) := !(openingShabbat && distinctCases)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 6 = ["לא", "לעולם", "רבנן", "וכגון", "שבא", "בשבת"] ∧
     (words.drop 6).take 8 = ["והא", "מדקתני", "סיפא", "חל", "ארבעה", "עשר", "להיות", "בשבת"]) ∧
    (compatible true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    ((words.drop 29).take 5 = ["מכלל", "דרישא", "לאו", "בשבת", "עסקינן"]) ∧
    (compatible s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShabbatInTheLaterClause
