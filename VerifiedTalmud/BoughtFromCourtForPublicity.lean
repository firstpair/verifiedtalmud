import VerifiedTalmud.Catalog
/-! 100b:1. Yes. Publicity. -/
namespace Talmud.BoughtFromCourtForPublicity
open Catalog

def words : List String := ["כל", "דזבין", "מבי", "דינא", "אדעתא", "למיפק", "ליה", "קלא", "הוא", "דזבין", "קמ\"ל:"]

abbrev publicity4668 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["כל", "דזבין", "מבי", "דינא"]) ∧
    (publicity4668 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["אדעתא", "למיפק", "ליה", "קלא", "הוא", "דזבין"]) ∧
    (publicity4668 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoughtFromCourtForPublicity
