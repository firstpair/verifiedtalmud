import VerifiedTalmud.Catalog
/-! 19b:1–2. Isolate the leaven restriction for Passover and the Festival-day restriction for Shavuot in the cited opinion. Use the two bars as applicable to the particular day. The contrast does not grant permission on every day of Sukkot. -/
namespace Talmud.ThreeFestivalCasesForTheThanksOffering
open Catalog

def paragraph1 : List String := ["אבל", "נדרים", "ונדבות", "דברי", "הכל", "אין", "קריבין", "ביום", "טוב"]
def paragraph2 : List String := ["והני", "תנאי", "כי", "הני", "תנאי", "דתניא", "אין", "מביאין", "תודה", "בחג", "המצות", "מפני", "חמץ", "שבה", "ולא", "בעצרת", "מפני", "שהוא", "יו\"ט", "אבל", "מביא", "אדם", "תודתו", "בחג", "הסוכות"]

def words : List String := paragraph1 ++ paragraph2
abbrev bring76 (leavenBar festivalBar : Bool) := !leavenBar && !festivalBar

theorem textualCase  :
    ((words.drop 15).take 8 = ["אין", "מביאין", "תודה", "בחג", "המצות", "מפני", "חמץ", "שבה"] ∧
     (words.drop 23).take 5 = ["ולא", "בעצרת", "מפני", "שהוא", "יו\"ט"]) ∧
    (bring76 true false = false ∧ bring76 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l f : Bool) :
    ((words.drop 28).take 6 = ["אבל", "מביא", "אדם", "תודתו", "בחג", "הסוכות"]) ∧
    (bring76 l f = true ↔ l = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.ThreeFestivalCasesForTheThanksOffering
