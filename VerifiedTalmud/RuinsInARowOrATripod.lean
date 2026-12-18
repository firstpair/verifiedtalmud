import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:2–4. In Rav’s. Rav had said that where one uses a place by lowering and the other by throwing, both are prohibited. He answers that the three ruins stand as a tripod, not in a row. -/
namespace Talmud.RuinsInARowOrATripod
open Catalog

def paragraph2 : List String := ["יתיב", "רב", "ברונא", "וקאמר", "להא", "שמעתא", "א\"ל", "רבי", "אליעזר", "בר", "בי", "רב", "אמר", "רב", "הכי", "א\"ל", "אין", "אחוי", "לי", "אושפיזיה", "אחוי", "ליה", "אתא", "לקמיה", "דרב", "א\"ל", "אמר", "מר", "הכי", "א\"ל", "אין"]
def paragraph3 : List String := ["א\"ל", "והא", "מר", "הוא", "דאמר", "לזה", "בשלשול", "ולזה", "בזריקה", "שניהן", "אסורין"]
def paragraph4 : List String := ["א\"ל", "מי", "סברת", "דקיימי", "כשורה", "לא", "דקיימי", "כחצובה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev statedFor (p : Person) : Option Person := if p = «rav-berona» then some «rav» else none
abbrev objectionStands (inRow bothProhibitedRule : Bool) := inRow && bothProhibitedRule

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 1).take 2 = ["רב", "ברונא"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "הכי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «academy-student-eruvin-85b» then decide ((paragraph2.drop 7).take 5 = ["רבי", "אליעזר", "בר", "בי", "רב"]) else
  false

theorem textualCase  :
    (participant «academy-student-eruvin-85b» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["יתיב", "רב", "ברונא", "וקאמר", "להא", "שמעתא"] ∧
     (words.drop 17).take 3 = ["אחוי", "לי", "אושפיזיה"]) ∧
    (statedFor «rav-berona» = some «rav»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r b : Bool) :
    (participant «academy-student-eruvin-85b» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 7 = ["מי", "סברת", "דקיימי", "כשורה", "לא", "דקיימי", "כחצובה"]) ∧
    (objectionStands false b = false ∧ (objectionStands r true = true ↔ r = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.RuinsInARowOrATripod
