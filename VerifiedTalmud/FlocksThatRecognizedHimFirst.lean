import VerifiedTalmud.Catalog
/-! 11b:9–10. Do not read “adi adayim” but “edrei adarim”: the children came home in flocks. The children raised in the fields recognized Him first, saying “This is my God”. The flags mark those children and the revelation at the sea. -/
namespace Talmud.FlocksThatRecognizedHimFirst
open Catalog

def paragraph9 : List String := ["וכיון", "שמתגדלין", "באין", "עדרים", "עדרים", "לבתיהן", "שנאמר", "(יחזקאל", "טז,", "ז)", "ותרבי", "ותגדלי", "ותבואי", "בעדי", "עדים", "אל", "תקרי", "בעדי", "עדים", "אלא", "בעדרי", "עדרים"]
def paragraph10 : List String := ["וכשנגלה", "הקב\"ה", "על", "הים", "הם", "הכירוהו", "תחלה", "שנאמר", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו"]

def words : List String := paragraph9 ++ paragraph10
abbrev readAs (written read : String) : Bool := written != read
abbrev recognizedFirst (raisedInField atSea : Bool) : Bool := raisedInField && atSea

theorem textualCase  :
    ((words.drop 15).take 7 = ["אל", "תקרי", "בעדי", "עדים", "אלא", "בעדרי", "עדרים"]) ∧
    (readAs "בעדי עדים" "בעדרי עדרים" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 3 = ["הם", "הכירוהו", "תחלה"]) ∧
    (recognizedFirst true true = true ∧ recognizedFirst false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlocksThatRecognizedHimFirst
