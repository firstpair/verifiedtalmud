import VerifiedTalmud.Catalog
/-! 7a:12. The flag says whether the decree would add impurity. We do not multiply rabbinic impurity. -/
namespace Talmud.NotAddingRabbinicImpurity
open Catalog

def words : List String := ["וכי", "תימא", "לענין", "טומאה", "נמי", "נגזור", "אפושי", "טומאה", "הוא", "ואפושי", "טומאה", "מדרבנן", "לא", "מפשינן"]

abbrev decree2950 (impurity : Bool) : Bool := !impurity

theorem textualCase  :
    ((words.drop 0).take 6 = ["וכי", "תימא", "לענין", "טומאה", "נמי", "נגזור"]) ∧
    (decree2950 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["ואפושי", "טומאה", "מדרבנן", "לא", "מפשינן"]) ∧
    (decree2950 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAddingRabbinicImpurity
