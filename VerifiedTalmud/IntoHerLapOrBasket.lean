import VerifiedTalmud.Catalog
/-! 78a:6. Divorced. The Gemara asks. -/
namespace Talmud.IntoHerLapOrBasket
open Catalog

def words : List String := ["לתוך", "חיקה", "או", "לתוך", "קלתה", "מגורשת:", "אמאי", "כליו", "של", "לוקח", "ברשות", "מוכר", "הוא"]

abbrev divorced3602 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["לתוך", "חיקה", "או", "לתוך", "קלתה", "מגורשת:"]) ∧
    (divorced3602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["אמאי", "כליו", "של", "לוקח", "ברשות", "מוכר", "הוא"]) ∧
    (divorced3602 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntoHerLapOrBasket
