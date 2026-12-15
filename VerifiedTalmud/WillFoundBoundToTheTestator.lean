import VerifiedTalmud.Catalog
/-! 135b:4–5. Assume the document was genuine. Contrast discovery alone with an effective grant to another before death. Compare the two quoted formulations without generalizing to every deed. -/
namespace Talmud.WillFoundBoundToTheTestator
open Catalog

def paragraph4 : List String := ["מתני'", "מי", "שמת", "ונמצאת", "דייתיקי", "קשורה", "על", "יריכו", "הרי", "זו", "אינה", "כלום", "זיכה", "בה", "לאחר", "בין", "מן", "היורשין", "בין", "שאינן", "מן", "היורשין", "דבריו", "קיימין:"]
def paragraph5 : List String := ["גמ׳", "תנו", "רבנן", "איזה", "היא", "דייתיקי", "כל", "שכתוב", "בה", "דא", "תהא", "למיקם", "ולהיות", "ואיזה", "היא", "מתנה", "כל", "שכתוב", "בה", "מהיום", "ולאחר", "מיתה"]

def words : List String := paragraph4 ++ paragraph5
abbrev effective (vested _heir : Bool) := vested
abbrev formulas := (paragraph5.drop 8).take 4

theorem textualCase (h : Bool) :
    ((words.drop 3).take 9 = ["ונמצאת", "דייתיקי", "קשורה", "על", "יריכו", "הרי", "זו", "אינה", "כלום"] ∧
     (words.drop 12).take 12 = ["זיכה", "בה", "לאחר", "בין", "מן", "היורשין", "בין", "שאינן", "מן", "היורשין", "דבריו", "קיימין:"]) ∧
    (effective false h = false ∧ effective true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 33).take 4 = ["דא", "תהא", "למיקם", "ולהיות"] ∧
     (words.drop 43).take 3 = ["מהיום", "ולאחר", "מיתה"]) ∧
    ("מהיום" ∉ formulas ∧ "מהיום" ∈ paragraph5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WillFoundBoundToTheTestator
