import VerifiedTalmud.Catalog
/-! 17b:2–3. The first flag marks a vow rather than an oath, the second a repeated identical content. A second vow takes effect. When the same oath is repeated, the second adds nothing. -/
namespace Talmud.VowWithinVowNotOath
open Catalog

def paragraph2 : List String := ["תנן", "יש", "נדר", "בתוך", "נדר", "ואין", "שבועה", "בתוך", "שבועה", "היכי", "דמי", "אילימא", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "למחר", "דכוותה", "גבי", "שבועה", "שלא", "אוכל", "תאנים", "וחזר", "ואמר", "שבועה", "שלא", "אוכל", "ענבים", "אמאי", "לא", "חלה", "שבועה", "על", "שבועה"]
def paragraph3 : List String := ["אלא", "היכי", "דמי", "דלא", "חלה", "שבועה", "על", "שבועה", "כגון", "דאמר", "שבועה", "שלא", "אוכל", "תאנים", "וחזר", "ואמר", "שבועה", "שלא", "אוכל", "תאנים", "דכוותה", "גבי", "נזירות", "היכי", "דמי", "דאמר", "הריני", "נזיר", "היום", "הריני", "נזיר", "היום", "וקתני", "יש", "נדר", "בתוך", "נדר", "קשיא", "לרב", "הונא"]

def words : List String := paragraph2 ++ paragraph3
abbrev secondTakesEffect (isVow sameContent : Bool) : Bool := isVow || !sameContent

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["תנן", "יש", "נדר", "בתוך", "נדר", "ואין", "שבועה", "בתוך", "שבועה"]) ∧
    (secondTakesEffect true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 45).take 12 = ["כגון", "דאמר", "שבועה", "שלא", "אוכל", "תאנים", "וחזר", "ואמר", "שבועה", "שלא", "אוכל", "תאנים"]) ∧
    (secondTakesEffect false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowWithinVowNotOath
