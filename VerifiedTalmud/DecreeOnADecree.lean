import VerifiedTalmud.Catalog
/-! 21a:5–8. Count the problems the act involves. A field has two problems. -/
namespace Talmud.DecreeOnADecree
open Catalog

def paragraph5 : List String := ["בסוריא", "משכירין", "בתים", "כו':", "מאי", "שנא", "מכירה", "דלא", "משום", "מכירה", "דארץ", "ישראל", "אי", "הכי", "משכירות", "נמי", "נגזור", "היא", "גופה", "גזרה", "ואנן", "ניקום", "וניגזור", "גזרה", "לגזרה"]
def paragraph6 : List String := ["והא", "שכירות", "שדה", "דבסוריא", "דגזרה", "לגזרה", "היא", "וקא", "גזרינן", "התם", "לאו", "גזרה", "הוא", "קסבר", "כיבוש", "יחיד", "שמיה", "כיבוש"]
def paragraph7 : List String := ["שדה", "דאית", "ביה", "תרתי", "גזרו", "ביה", "רבנן", "בתים", "דלית", "בהו", "תרתי", "לא", "גזרו", "בהו", "רבנן:"]
def paragraph8 : List String := ["בחוץ", "לארץ", "וכו':", "שדה", "דאית", "ביה", "תרתי", "גזרו", "בהו", "רבנן", "בתים", "דלית", "בהו", "תרתי", "לא", "גזרו", "בהו", "רבנן:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev decreed2253 (problems : Nat) : Bool := decide (2 ≤ problems)

theorem textualCase  :
    ((words.drop 17).take 8 = ["היא", "גופה", "גזרה", "ואנן", "ניקום", "וניגזור", "גזרה", "לגזרה"]) ∧
    (decreed2253 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 7 = ["שדה", "דאית", "ביה", "תרתי", "גזרו", "ביה", "רבנן"]) ∧
    (decreed2253 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecreeOnADecree
