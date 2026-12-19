import VerifiedTalmud.Catalog
/-! 7b:5. The flag says whether counting; forbidden. Not confirmed days. -/
namespace Talmud.ConfirmedLeperIntimacy
open Catalog

def words : List String := ["למימרא", "דמוחלט", "מותר", "בתשמיש", "המטה", "אין", "והתניא", "(ויקרא", "יד,", "ח)", "וישב", "מחוץ", "לאהלו", "שבעת", "ימים", "שיהא", "אסור", "בתשמיש", "המטה", "ואין", "אהלו", "אלא", "אשתו", "שנאמר", "(דברים", "ה,", "ל)", "לך", "אמור", "להם", "שובו", "לכם", "לאהליכם", "ר'", "יהודה", "אומר", "(יחזקאל", "מד,", "כו)", "שבעת", "ימים", "יספרו", "לו", "ימי", "ספירו", "ולא", "ימי", "חלוטו"]

abbrev forbidden4702 (counting : Bool) : Bool := counting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 9 = ["וישב", "מחוץ", "לאהלו", "שבעת", "ימים", "שיהא", "אסור", "בתשמיש", "המטה"]) ∧
    (forbidden4702 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 43).take 5 = ["ימי", "ספירו", "ולא", "ימי", "חלוטו"]) ∧
    (forbidden4702 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfirmedLeperIntimacy
