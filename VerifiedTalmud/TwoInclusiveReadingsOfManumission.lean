import VerifiedTalmud.Catalog
/-! 23a:12–13. The simultaneous acquisition argument calls for personal receipt. Hold the separate interpretation of money arbitrary. Take personal payment and third-party receipt of the bill as given. Test when both readings could be combined as the objection suggests. -/
namespace Talmud.TwoInclusiveReadingsOfManumission
open Catalog

def paragraph12 : List String := ["וכ\"ת", "מאי", "ע\"י", "עצמו", "אף", "ע\"י", "עצמו", "וקמ\"ל", "דיש", "קנין", "לעבד", "בלא", "רבו", "א\"ה", "אימא", "סיפא", "בשטר", "ע\"י", "אחרים", "ולא", "על", "ידי", "עצמו", "והא", "קיימא", "לן", "דגיטו", "וידו", "באין", "כאחד"]
def paragraph13 : List String := ["וכי", "תימא", "מאי", "ע\"י", "אחרים", "אף", "ע\"י", "אחרים", "והא", "קמ\"ל", "דזכות", "הוא", "לעבד", "שיצא", "מיד", "רבו", "לחירות", "אי", "הכי", "נערבינהו", "וניתנינהו", "בכסף", "ובשטר", "בין", "ע\"י", "אחרים", "בין", "על", "ידי", "עצמו"]

def words : List String := paragraph12 ++ paragraph13
abbrev routes (moneyInclusive billInclusive money self : Bool) := if money then self || moneyInclusive else !self || billInclusive

theorem textualCase (m b : Bool) :
    ((words.drop 16).take 7 = ["בשטר", "ע\"י", "אחרים", "ולא", "על", "ידי", "עצמו"] ∧
     (words.drop 23).take 7 = ["והא", "קיימא", "לן", "דגיטו", "וידו", "באין", "כאחד"]) ∧
    (routes m b false true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m b : Bool) :
    ((words.drop 35).take 3 = ["אף", "ע\"י", "אחרים"] ∧
     (words.drop 47).take 4 = ["אי", "הכי", "נערבינהו", "וניתנינהו"]) ∧
    ((∀ s : Bool, routes m b true s = routes m b false s) ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.TwoInclusiveReadingsOfManumission
