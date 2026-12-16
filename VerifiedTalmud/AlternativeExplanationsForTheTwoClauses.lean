import VerifiedTalmud.Catalog
/-! 86a:10–11. Allow either perceived validity or no need for meat to explain abstention. With the second explanation available the observation cannot distinguish the two judgments. Use the same alternatives for the act of covering. An ordinary cleaning motive can account for the observation even without a judgment of validity. -/
namespace Talmud.AlternativeExplanationsForTheTwoClauses
open Catalog

def paragraph10 : List String := ["סיפא", "נמי", "כיון", "דקאמרי", "רבנן", "אסור", "לשחוט", "אחריהם", "אמרי", "שחיטה", "מעלייתא", "היא", "ואתי", "למיכל", "משחיטתן"]
def paragraph11 : List String := ["סיפא", "אמרי", "בשרא", "דלא", "קא", "מיבעיא", "ליה", "רישא", "נמי", "אמרי", "לנקר", "חצירו", "הוא", "צריך"]

def words : List String := paragraph10 ++ paragraph11
abbrev ambiguous164 (valid other : Bool) := valid || other

theorem textualCase (v : Bool) :
    ((words.drop 8).take 4 = ["אמרי", "שחיטה", "מעלייתא", "היא"] ∧
     (words.drop 15).take 7 = ["סיפא", "אמרי", "בשרא", "דלא", "קא", "מיבעיא", "ליה"]) ∧
    (ambiguous164 v true = ambiguous164 (!v) true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    ((words.drop 22).take 7 = ["רישא", "נמי", "אמרי", "לנקר", "חצירו", "הוא", "צריך"]) ∧
    (ambiguous164 true c ≠ ambiguous164 false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AlternativeExplanationsForTheTwoClauses
