import VerifiedTalmud.Catalog
/-! 36a:10. Asked. Discs. -/
namespace Talmud.AnnulledByDiscs
open Catalog

def words : List String := ["מעיקרא", "במאי", "אפקעינהו", "בדיסקי:"]

abbrev means3641 : String := "discs"

theorem textualCase  :
    ((words.drop 0).take 3 = ["מעיקרא", "במאי", "אפקעינהו"]) ∧
    (means3641 = "discs") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 1 = ["בדיסקי:"]) ∧
    (means3641 = "discs") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnnulledByDiscs
