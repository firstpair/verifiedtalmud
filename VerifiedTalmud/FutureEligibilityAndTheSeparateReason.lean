import VerifiedTalmud.Catalog
/-! 112b:19–21. Compare only categories the passage treats as sustainable, absent the separate protective rationale. The flags encode the historical argument. The objection concerns a category expected to reach eligibility. The reply supplies a separate protective reason in that case. -/
namespace Talmud.FutureEligibilityAndTheSeparateReason
open Catalog

def paragraph19 : List String := ["חרש", "וחרשת", "דקיימא", "תקנתא", "דרבנן", "תקינו", "להו", "רבנן", "נשואין", "שוטה", "ושוטה", "דלא", "קיימא", "תקנתא", "דרבנן", "דאין", "אדם", "דר", "עם", "נחש", "בכפיפה", "אחת", "לא", "תקינו", "רבנן", "נשואין"]
def paragraph20 : List String := ["ומאי", "שנא", "קטן", "דלא", "תקינו", "רבנן", "נשואין", "וחרש", "תקינו", "ליה", "רבנן", "נשואין", "חרש", "דלא", "אתי", "לכלל", "נשואין", "תקינו", "רבנן", "נשואין", "קטן", "דאתי", "לכלל", "נשואין", "לא", "תקינו", "רבנן", "נשואין"]
def paragraph21 : List String := ["והרי", "קטנה", "דאתיא", "לכלל", "נשואין", "ותקינו", "רבנן", "נשואין", "התם", "שלא", "ינהגו", "[בה]", "מנהג", "הפקר"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev enacted (sustainable later separate : Bool) := sustainable && (!later || separate)

theorem textualCase (l : Bool) :
    ((words.drop 2).take 7 = ["דקיימא", "תקנתא", "דרבנן", "תקינו", "להו", "רבנן", "נשואין"] ∧
     (words.drop 46).take 8 = ["קטן", "דאתי", "לכלל", "נשואין", "לא", "תקינו", "רבנן", "נשואין"]) ∧
    (enacted true l false = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 54).take 8 = ["והרי", "קטנה", "דאתיא", "לכלל", "נשואין", "ותקינו", "רבנן", "נשואין"] ∧
     (words.drop 62).take 6 = ["התם", "שלא", "ינהגו", "[בה]", "מנהג", "הפקר"]) ∧
    (enacted true l true ≠ enacted true l false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FutureEligibilityAndTheSeparateReason
