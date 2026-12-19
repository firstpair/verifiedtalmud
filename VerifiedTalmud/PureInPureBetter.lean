import VerifiedTalmud.Catalog
/-! 82a:2–3. Condition. Pure in pure. -/
namespace Talmud.PureInPureBetter
open Catalog

def paragraph2 : List String := ["אבל", "לא", "נימוח", "מאי", "לא", "תעלה", "אדתני", "אבל", "חתיכה", "של", "חטאת", "טהורה", "שנתערבה", "במאה", "חתיכות", "של", "חולין", "טהורות", "לא", "תעלה", "ניפלוג", "וניתני", "בדידה", "בד\"א", "בשנימוחה", "אבל", "לא", "נימוחה", "לא", "תעלה"]
def paragraph3 : List String := ["טהורות", "בטהורות", "עדיף", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev preferred5322 : Bool := true

theorem textualCase  :
    ((words.drop 23).take 7 = ["בד\"א", "בשנימוחה", "אבל", "לא", "נימוחה", "לא", "תעלה"]) ∧
    (preferred5322 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 4 = ["טהורות", "בטהורות", "עדיף", "ליה"]) ∧
    (preferred5322 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureInPureBetter
