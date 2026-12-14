import VerifiedTalmud.Catalog
/-! 76a:1–2. They read “outside” as a betrothed woman who still sits outside. A married widow they released to a stranger. He extends the status to unions forbidden by a plain prohibition. -/
namespace Talmud.SamaritanLevirateReading
open Catalog

def paragraph1 : List String := ["ופוטרים", "את", "הנשואות", "מאי", "דרשי", "(דברים", "כה,", "ה)", "לא", "תהיה", "אשת", "המת", "החוצה", "לאיש", "זר", "הך", "דיתבה", "חוצה", "היא", "לא", "תהיה", "לאיש", "זר", "אבל", "הך", "דלא", "יתבה", "חוצה", "תהיה", "לאיש", "זר"]
def paragraph2 : List String := ["ורבי", "עקיבא", "לטעמיה", "דאמר", "יש", "ממזר", "מחייבי", "לאוין"]

def words : List String := paragraph1 ++ paragraph2
abbrev bound (widow sitsOutside : Bool) := widow && sitsOutside
abbrev mamzer (karetUnion lavUnion : Bool) := karetUnion || lavUnion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 31).take 3 = ["ורבי", "עקיבא", "לטעמיה"]) else
  false

theorem textualCase (w o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 16 = ["הך", "דיתבה", "חוצה", "היא", "לא", "תהיה", "לאיש", "זר", "אבל", "הך", "דלא", "יתבה", "חוצה", "תהיה", "לאיש", "זר"]) ∧
    (bound w o = true ↔ w = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (k l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 4 = ["יש", "ממזר", "מחייבי", "לאוין"]) ∧
    (mamzer k l = false ↔ k = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.SamaritanLevirateReading
