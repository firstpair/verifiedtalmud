import VerifiedTalmud.Catalog
/-! 53b:8. Asked. Mere nullification. -/
namespace Talmud.NullificationSuffices
open Catalog

def words : List String := ["ואי", "משום", "הנך", "דמעיקרא", "בביטולא", "בעלמא", "סגי", "להו"]

abbrev suffices3819 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואי", "משום", "הנך", "דמעיקרא"]) ∧
    (suffices3819 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["בביטולא", "בעלמא", "סגי", "להו"]) ∧
    (suffices3819 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NullificationSuffices
