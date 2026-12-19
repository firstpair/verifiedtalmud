import VerifiedTalmud.Catalog
/-! 6a:1. Of shadow. Not. -/
namespace Talmud.ShadowOfShadow
open Catalog

def words : List String := ["בבואה", "לבבואה", "דבבואה", "נידע", "דאתי", "לביתיה", "ולאו", "מילתא", "היא", "דילמא", "חלשא", "דעתיה", "ומתרע", "מזליה"]

abbrev sign4666 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["בבואה", "לבבואה", "דבבואה"]) ∧
    (sign4666 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["ולאו", "מילתא", "היא"]) ∧
    (sign4666 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShadowOfShadow
