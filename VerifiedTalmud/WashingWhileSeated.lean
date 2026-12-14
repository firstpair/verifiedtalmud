import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:15. A true flag marks standing. Rav Sama, son of Rav Ashi, asks about sitting. The answer treats the washing as part of the service, which is performed standing. -/
namespace Talmud.WashingWhileSeated
open Catalog

def words : List String := ["א\"ל", "רב", "סמא", "בריה", "דרב", "אשי", "לרבינא", "וליתיב", "מיתב", "ולקדש", "אמר", "קרא", "(שמות", "ל,", "כ)", "לשרת", "ושירות", "מעומד", "הוא:"]

abbrev validService (standing : Bool) := standing

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rav-ashi» then decide ((words.drop 2).take 4 = ["סמא", "בריה", "דרב", "אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 7).take 3 = ["וליתיב", "מיתב", "ולקדש"]) ∧
    (validService s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sama-b-rav-ashi» = true ∧
     (words.drop 15).take 4 = ["לשרת", "ושירות", "מעומד", "הוא:"]) ∧
    (validService s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WashingWhileSeated
