import VerifiedTalmud.Catalog
/-! 15b:14. Aḥer here names Elisha ben Avuya. The first report describes Greek song never ceasing from his mouth. The account describes many sectarian books falling from his lap on rising in the study hall. -/
namespace Talmud.AhersSongsAndBooks
open Catalog

def words : List String := ["אחר", "מאי", "זמר", "יווני", "לא", "פסק", "מפומיה", "אמרו", "עליו", "על", "אחר", "בשעה", "שהיה", "עומד", "מבית", "המדרש", "הרבה", "ספרי", "מינין", "נושרין", "מחיקו"]

abbrev song566 := (words.drop 2).take 5
abbrev books566 := words.reverse.take 5

def inPassage (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((words.drop 0).take 1 = ["אחר"]) else
  false

theorem textualCase  :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 0).take 7 = ["אחר", "מאי", "זמר", "יווני", "לא", "פסק", "מפומיה"]) ∧
    (song566 = ["זמר", "יווני", "לא", "פסק", "מפומיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 7).take 4 = ["אמרו", "עליו", "על", "אחר"] ∧
     (words.drop 16).take 5 = ["הרבה", "ספרי", "מינין", "נושרין", "מחיקו"]) ∧
    (books566.reverse = ["הרבה", "ספרי", "מינין", "נושרין", "מחיקו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhersSongsAndBooks
