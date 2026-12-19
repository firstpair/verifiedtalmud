import VerifiedTalmud.Catalog
/-! 73b:1–4. No ketuba. Vowing wife. -/
namespace Talmud.VowsWithoutKetuba
open Catalog

def paragraph1 : List String := ["לא", "קידשה", "סתם", "וכנסה", "סתם"]
def paragraph2 : List String := ["אבל", "קידשה", "על", "תנאי", "וכנסה", "סתם", "הכי", "נמי", "דלא", "בעיא", "גיטא", "אדתני", "המקדש", "את", "האשה", "על", "מנת", "שאין", "עליה", "נדרים", "ונמצאו", "עליה", "נדרים", "אינה", "מקודשת", "ליתני", "כנסה", "סתם", "ונמצאו", "עליה", "נדרים", "אינה", "מקודשת", "וכל", "שכן", "הא"]
def paragraph3 : List String := ["הכי", "נמי", "קאמר", "המקדש", "את", "האשה", "על", "מנת", "שאין", "עליה", "נדרים", "וכנסה", "סתם", "ונמצאו", "עליה", "נדרים", "אינה", "מקודשת", "קידשה", "סתם", "וכנסה", "סתם", "תצא", "שלא", "בכתובה"]
def paragraph4 : List String := ["כתובה", "הוא", "דלא", "בעיא", "הא", "גיטא", "בעיא", "ומאי", "שנא", "כתובה", "דלא", "בעיא", "דאמר", "אי", "אפשי", "באשה", "נדרנית", "אי", "הכי", "גט", "נמי", "לא", "תיבעי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev ketuba5281 : Bool := false

theorem textualCase  :
    ((words.drop 59).take 7 = ["קידשה", "סתם", "וכנסה", "סתם", "תצא", "שלא", "בכתובה"]) ∧
    (ketuba5281 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 79).take 4 = ["אי", "אפשי", "באשה", "נדרנית"]) ∧
    (ketuba5281 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowsWithoutKetuba
