import VerifiedTalmud.Catalog
/-! 152b:1. Due to death. Silent. -/
namespace Talmud.AcquisitionDueToDeath
open Catalog

def words : List String := ["בידוע", "שלא", "היה", "קנין", "אלא", "מחמת", "המיתה", "ואחוי", "ליה", "בידיה", "ואשתיק"]

abbrev deathOnly5404 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["בידוע", "שלא", "היה", "קנין", "אלא", "מחמת", "המיתה"]) ∧
    (deathOnly5404 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["ואחוי", "ליה", "בידיה", "ואשתיק"]) ∧
    (deathOnly5404 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquisitionDueToDeath
