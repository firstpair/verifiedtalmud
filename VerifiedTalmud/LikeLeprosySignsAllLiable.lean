import VerifiedTalmud.Catalog
/-! 3b:1. Taught. All liable. -/
namespace Talmud.LikeLeprosySignsAllLiable
open Catalog

def words : List String := ["הא", "דומיא", "דמראות", "נגעים", "קתני", "מה", "התם", "כולהו", "לחיובא", "אף", "הכא", "נמי", "כולהו", "לחיובא"]

abbrev allLiable4135 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["הא", "דומיא", "דמראות", "נגעים", "קתני"]) ∧
    (allLiable4135 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אף", "הכא", "נמי", "כולהו", "לחיובא"]) ∧
    (allLiable4135 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeLeprosySignsAllLiable
