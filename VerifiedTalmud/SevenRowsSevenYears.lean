import VerifiedTalmud.Catalog
/-! 117a:22–23. Number the rows from the front, starting at one. Rav Kahana is the subject but is not named in these paragraphs. He asks that each row stand in place of one year of the silence Rav imposed. -/
namespace Talmud.SevenRowsSevenYears
open Catalog

def paragraph22 : List String := ["למחר", "אותבוה", "בדרא", "קמא", "קמיה", "דר'", "יוחנן", "אמר", "שמעתתא", "ולא", "אקשי", "שמעתתא", "ולא", "אקשי", "אנחתיה", "אחורי", "שבע", "דרי", "עד", "דאותביה", "בדרא", "בתרא", "א\"ל", "רבי", "יוחנן", "לר\"ש", "בן", "לקיש", "ארי", "שאמרת", "נעשה", "שועל"]
def paragraph23 : List String := ["אמר", "יהא", "רעוא", "דהני", "שבע", "דרי", "להוו", "חילוף", "שבע", "שנין", "דאמר", "לי", "רב", "קם", "אכרעיה", "א\"ל", "נהדר", "מר", "ברישא", "אמר", "שמעתתא", "ואקשי", "אוקמיה", "בדרא", "קמא", "אמר", "שמעתתא", "ואקשי"]

def words : List String := paragraph22 ++ paragraph23


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 2 = ["בן", "לקיש"]) else
  if p = «rav» then decide ((words.drop 42).take 3 = ["דאמר", "לי", "רב"]) else
  false

theorem textualCase (r b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["אנחתיה", "אחורי", "שבע", "דרי"]) ∧
    (r = 1 → b = 7 → r + b = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 4 = ["להוו", "חילוף", "שבע", "שנין"]) ∧
    (y = 7 → d = 7 → y - d = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenRowsSevenYears
