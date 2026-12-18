import VerifiedTalmud.Catalog
/-! 4b:1. Vocalization decides. Vocalization is authoritative. -/
namespace Talmud.VocalizationIsAuthoritative
open Catalog

def words : List String := ["אמרת", "יש", "אם", "למקרא"]

abbrev reading3298 : String := "milk"

theorem textualCase  :
    ((words.drop 0).take 1 = ["אמרת"]) ∧
    (reading3298 = "milk") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["יש", "אם", "למקרא"]) ∧
    (reading3298 = "milk") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VocalizationIsAuthoritative
