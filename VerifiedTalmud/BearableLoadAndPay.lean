import VerifiedTalmud.Catalog
/-! 33a:3–4. A true flag marks a load the animal can bear. A true flag means the unloading is done for pay, which is how the phrase is read since the verse requires helping. -/
namespace Talmud.BearableLoadAndPay
open Catalog

def paragraph3 : List String := ["ה\"נ", "מסתברא", "דקתני", "תחת", "משאו", "משאוי", "שיכול", "לעמוד", "בו", "מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "רבי", "יוסי", "הגלילי", "ש\"מ"]
def paragraph4 : List String := ["ומי", "מצית", "מוקמת", "לה", "כרבי", "יוסי", "הגלילי", "והא", "קתני", "סיפא", "תחת", "משאו", "ולא", "מפורק", "מאי", "לא", "מפורק", "אילימא", "לא", "מפורק", "כלל", "הא", "כתיב", "(דברים", "כב,", "ד)", "הקם", "תקים", "עמו", "אלא", "פשיטא", "לא", "מפורק", "בחנם", "אלא", "בשכר", "מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "רבנן", "לעולם", "ר'", "יוסי", "הגלילי", "היא", "ובטעינה", "סבר", "לה", "כרבנן"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustHelp (bearable : Bool) := bearable
abbrev unloadFree (forPay : Bool) := !forPay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 17).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 5).take 4 = ["משאוי", "שיכול", "לעמוד", "בו"]) ∧
    (mustHelp b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 49).take 7 = ["אלא", "פשיטא", "לא", "מפורק", "בחנם", "אלא", "בשכר"]) ∧
    (unloadFree p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BearableLoadAndPay
