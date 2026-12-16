import VerifiedTalmud.Catalog
/-! 101a:7. Model the two proposed definitions by a single plank and a missing sill. Both readings retain the dragging condition. Agreement on exclusion requires both physical features. The text leaves the two interpretations distinct. -/
namespace Talmud.AlternativeDefinitionsOfAWidowedDoor
open Catalog

def words : List String := ["תני", "ר'", "חייא", "דלת", "אלמנה", "הנגררת", "אין", "נועלין", "בה", "היכי", "דמי", "דלת", "אלמנה", "איכא", "דאמרי", "דחד", "שיפא", "ואיכא", "דאמרי", "דלית", "ליה", "גשמה"]

abbrev barred168 (drags single lacksSill : Bool) := (drags && single, drags && lacksSill)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 1 = ["חייא"]) else
  false

theorem textualCase (d p s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 9 = ["תני", "ר'", "חייא", "דלת", "אלמנה", "הנגררת", "אין", "נועלין", "בה"] ∧
     (words.drop 13).take 9 = ["איכא", "דאמרי", "דחד", "שיפא", "ואיכא", "דאמרי", "דלית", "ליה", "גשמה"]) ∧
    ((barred168 d p s).1 ≠ (barred168 d p s).2 ↔ d = true ∧ p ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> cases s <;> decide

theorem consequence (p s : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 7 = ["דחד", "שיפא", "ואיכא", "דאמרי", "דלית", "ליה", "גשמה"]) ∧
    (barred168 true p s = (true,true) ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.AlternativeDefinitionsOfAWidowedDoor
