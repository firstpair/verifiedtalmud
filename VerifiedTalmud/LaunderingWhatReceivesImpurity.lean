import VerifiedTalmud.Catalog
/-! 94a:1. No; the verse says “garment”, and a hide just flayed does not yet receive impurity. The flags mark susceptibility to impurity and sprinkling. Just as a garment receives impurity, so anything that receives impurity must be laundered where the blood was sprinkled. -/
namespace Talmud.LaunderingWhatReceivesImpurity
open Catalog

def words : List String := ["וכל", "מיני", "בגדים", "תלמוד", "לומר", "(ויקרא", "ו,", "כ)", "אשר", "עליה", "תכבס", "יכול", "שאני", "מרבה", "עור", "משהופשט", "ת\"ל", "בגד", "מה", "בגד", "דבר", "המקבל", "טומאה", "אף", "כל", "דבר", "המקבל", "טומאה"]

abbrev mustLaunder (receivesImpurity sprinkled : Bool) : Bool := receivesImpurity && sprinkled

theorem textualCase (s : Bool) :
    ((words.drop 11).take 5 = ["יכול", "שאני", "מרבה", "עור", "משהופשט"]) ∧
    (mustLaunder false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 18).take 5 = ["מה", "בגד", "דבר", "המקבל", "טומאה"]) ∧
    (mustLaunder true true = true ∧ mustLaunder r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LaunderingWhatReceivesImpurity
