import VerifiedTalmud.Catalog
/-! 11b:3. Asked. Excluded. -/
namespace Talmud.HouseExcludesHolyChambers
open Catalog

def words : List String := ["יכול", "שאני", "מרבה", "אף", "הר", "הבית", "והלשכות", "והעזרות", "ת\"ל", "בית", "מה", "בית", "שהוא", "חול", "אף", "כל", "שהוא", "חול", "יצאו", "אלו", "שהן", "קודש", "תיובתא"]

abbrev mezuza5021 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 8 = ["יכול", "שאני", "מרבה", "אף", "הר", "הבית", "והלשכות", "והעזרות"]) ∧
    (mezuza5021 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["יצאו", "אלו", "שהן", "קודש", "תיובתא"]) ∧
    (mezuza5021 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseExcludesHolyChambers
