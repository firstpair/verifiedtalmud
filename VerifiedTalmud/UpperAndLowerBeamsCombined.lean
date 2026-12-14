import VerifiedTalmud.Catalog
/-! 22b:4–5. Heights are in cubits; the upper beam may not be above twenty and the lower beam may not be below ten. The gap is in handbreadths; less than three counts as joined, and three does not. -/
namespace Talmud.UpperAndLowerBeamsCombined
open Catalog

def paragraph4 : List String := ["היו", "אחת", "למעלה", "ואחת", "למטה", "רבי", "יוסי", "בר'", "יהודה", "אומר", "רואין", "העליונה", "כאילו", "היא", "למטה", "ואת", "התחתונה", "כאילו", "היא", "למעלה", "ובלבד", "שלא", "תהא", "עליונה", "למעלה", "מעשרים", "אמה", "והתחתונה", "למטה", "מעשרה", "הא", "זה", "וזה", "בתוך", "עשרים", "אמרינן", "חבוט", "רמי", "אע\"ג", "דלית", "ביה", "טפח"]
def paragraph5 : List String := ["א\"ל", "תריץ", "ואימא", "הכי", "ובלבד", "שלא", "תהא", "עליונה", "למעלה", "מעשרים", "אלא", "בתוך", "עשרים", "והתחתונה", "סמוכה", "לה", "בפחות", "משלשה", "אי", "נמי", "בלבד", "שלא", "תהא", "תחתונה", "למטה", "מעשרה", "אלא", "למעלה", "מעשרה", "ועליונה", "סמוכה", "לה", "בפחות", "משלשה", "אבל", "שלשה", "כיון", "דלית", "ביה", "טפח", "לא", "אמרינן", "חבוט", "רמי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev combines (upperHeight lowerHeight : Nat) : Bool := decide (upperHeight ≤ 20 ∧ lowerHeight ≥ 10)
abbrev adjacent (gap : Nat) : Bool := decide (gap < 3)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 10).take 5 = ["רואין", "העליונה", "כאילו", "היא", "למטה"]) ∧
    (combines 20 10 = true ∧ combines 21 10 = false ∧ combines 20 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 56).take 4 = ["סמוכה", "לה", "בפחות", "משלשה"]) ∧
    (adjacent 2 = true ∧ adjacent 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperAndLowerBeamsCombined
