import VerifiedTalmud.Catalog
/-! 6a:1. The flag says whether partners own it. Then the heirs could. -/
namespace Talmud.PartnersCannotSubstitute
open Catalog

def words : List String := ["ושותפין", "לא", "מצו", "ממירין", "אלא", "אי", "אמרת", "לא", "קניא", "להו", "אמורי", "נמי", "לימרו"]

abbrev substitute3690 (partners : Bool) : Bool := !partners

theorem textualCase  :
    ((words.drop 0).take 4 = ["ושותפין", "לא", "מצו", "ממירין"]) ∧
    (substitute3690 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 9 = ["אלא", "אי", "אמרת", "לא", "קניא", "להו", "אמורי", "נמי", "לימרו"]) ∧
    (substitute3690 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersCannotSubstitute
