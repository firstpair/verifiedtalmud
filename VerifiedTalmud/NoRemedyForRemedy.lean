import VerifiedTalmud.Catalog
/-! 5b:1. No. Not. -/
namespace Talmud.NoRemedyForRemedy
open Catalog

def words : List String := ["ותקנתא", "לתקנתא", "לא", "עבדינן"]

abbrev remedy4357 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ותקנתא", "לתקנתא"]) ∧
    (remedy4357 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לא", "עבדינן"]) ∧
    (remedy4357 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoRemedyForRemedy
