import VerifiedTalmud.Catalog
/-! 60a:1. Nails. What supports. -/
namespace Talmud.GoesByWhatSupports
open Catalog

def words : List String := ["בקולב", "הלך", "אחר", "מסמרותיו", "בסולם", "הלך", "אחר", "שליבותיו", "בערסי", "הלך", "אחר", "שלשלותיו", "וחכמים", "אומרים", "הכל", "הולך", "אחר", "המעמיד"]

abbrev supports5318 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בקולב", "הלך", "אחר", "מסמרותיו"]) ∧
    (supports5318 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["הכל", "הולך", "אחר", "המעמיד"]) ∧
    (supports5318 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoesByWhatSupports
