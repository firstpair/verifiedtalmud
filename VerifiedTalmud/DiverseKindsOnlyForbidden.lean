import VerifiedTalmud.Catalog
/-! 91b:1. The flag says whether the animals are one species. Same species is permitted. -/
namespace Talmud.DiverseKindsOnlyForbidden
open Catalog

def words : List String := ["אילו", "נאמר", "(ויקרא", "יט,", "יט)", "בהמתך", "לא", "תרביע", "הייתי", "אומר", "לא", "יאחוז", "אדם", "את", "הבהמה", "כדי", "שיעלה", "עליה", "זכר", "תלמוד", "לומר", "כלאים", "כלאים", "הוא", "דאסור", "הא", "מין", "במינו", "שרי"]

abbrev forbidden3198 (sameSpecies : Bool) : Bool := !sameSpecies

theorem textualCase  :
    ((words.drop 5).take 3 = ["בהמתך", "לא", "תרביע"]) ∧
    (forbidden3198 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["כלאים", "הוא", "דאסור", "הא", "מין", "במינו", "שרי"]) ∧
    (forbidden3198 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiverseKindsOnlyForbidden
