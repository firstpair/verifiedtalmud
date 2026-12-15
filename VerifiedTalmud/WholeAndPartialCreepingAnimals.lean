import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:1. Use an abstract qualifying part. The amount that qualifies is left unspecified. For an incomplete creature the second reading retains a qualification on the fragment. -/
namespace Talmud.WholeAndPartialCreepingAnimals
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "מדיסקרתא", "ת\"ש", "(ויקרא", "יא,", "לא)", "בהם", "יכול", "בכולן", "ת\"ל", "מהם", "אי", "מהם", "יכול", "מקצתן", "ת\"ל", "בהם"]

abbrev admitted (whole sufficientPart : Bool) := whole || sufficientPart

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "מדיסקרתא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 8).take 5 = ["בהם", "יכול", "בכולן", "ת\"ל", "מהם"]) ∧
    (admitted w true ≠ w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     (words.drop 13).take 6 = ["אי", "מהם", "יכול", "מקצתן", "ת\"ל", "בהם"]) ∧
    (admitted false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WholeAndPartialCreepingAnimals
