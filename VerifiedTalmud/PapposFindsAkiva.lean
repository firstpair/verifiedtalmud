import VerifiedTalmud.Catalog
/-! 61b:6. Record who is described as gathering assemblies. Pappos asks the question. The model records only the teacher named. -/
namespace Talmud.PapposFindsAkiva
open Catalog

def words : List String := ["תנו", "רבנן", "פעם", "אחת", "גזרה", "מלכות", "הרשעה", "שלא", "יעסקו", "ישראל", "בתורה", "בא", "פפוס", "בן", "יהודה", "ומצאו", "לרבי", "עקיבא", "שהיה", "מקהיל", "קהלות", "ברבים", "ועוסק", "בתורה", "אמר", "ליה", "עקיבא", "אי", "אתה", "מתירא", "מפני", "מלכות"]

abbrev taught (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «pappos-b-yehudah» then decide ((words.drop 12).take 3 = ["פפוס", "בן", "יהודה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «pappos-b-yehudah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 9 = ["ומצאו", "לרבי", "עקיבא", "שהיה", "מקהיל", "קהלות", "ברבים", "ועוסק", "בתורה"]) ∧
    (taught «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «pappos-b-yehudah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 27).take 5 = ["אי", "אתה", "מתירא", "מפני", "מלכות"]) ∧
    (taught «pappos-b-yehudah» = false ∧ ∀ p : Person, taught p = true → p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.PapposFindsAkiva
