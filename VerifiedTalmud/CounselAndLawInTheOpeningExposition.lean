import VerifiedTalmud.Catalog
/-! 87a:1. The counselor appears as the gloss and again in the quotation. Distinguish halakha from the inference associated with judgment in the exposition. -/
namespace Talmud.CounselAndLawInTheOpeningExposition
open Catalog

def words : List String := ["במופלא", "שבב\"ד", "הכתוב", "מדבר", "ממך", "זה", "יועץ", "וכן", "הוא", "אומר", "(נחום", "א,", "יא)", "ממך", "יצא", "חושב", "על", "ה'", "רעה", "יועץ", "בליעל", "דבר", "זו", "הלכה", "למשפט", "זה", "הדין"]

abbrev gloss64 (x : String) := ((words.drop (words.idxOf x + 2)).head?)

def inPassage (p : Person) : Bool :=
  if p = «nachum» then decide ((words.drop 10).take 1 = ["(נחום"]) else
  false

theorem textualCase  :
    (inPassage «nachum» = true ∧
     (words.drop 4).take 3 = ["ממך", "זה", "יועץ"] ∧
     (words.drop 13).take 8 = ["ממך", "יצא", "חושב", "על", "ה'", "רעה", "יועץ", "בליעל"]) ∧
    (gloss64 "ממך" = some "יועץ" ∧ words.count "יועץ" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nachum» = true ∧
     (words.drop 21).take 6 = ["דבר", "זו", "הלכה", "למשפט", "זה", "הדין"]) ∧
    (gloss64 "דבר" = some "הלכה" ∧ gloss64 "למשפט" = some "הדין" ∧ gloss64 "דבר" ≠ gloss64 "למשפט") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CounselAndLawInTheOpeningExposition
