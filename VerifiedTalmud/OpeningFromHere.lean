import VerifiedTalmud.Catalog
/-! 10b:30. This section. Here. -/
namespace Talmud.OpeningFromHere
open Catalog

def words : List String := ["רב", "דימי", "בר", "יצחק", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא"]

abbrev opened4613 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["פתח", "לה", "פיתחא", "להאי", "פרשתא"]) ∧
    (opened4613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 1 = ["מהכא"]) ∧
    (opened4613 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningFromHere
