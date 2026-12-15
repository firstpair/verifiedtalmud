import VerifiedTalmud.Catalog
/-! 62b:10–12. Use true for mixed sacrificial purpose and false for a mixed group of intended eaters. Compare only the two mixed cases. Separability means that the ineligible diners can be identified separately. -/
namespace Talmud.MixedPurposeAndMixedEaters
open Catalog

def paragraph10 : List String := ["כי", "שקיל", "ואזיל", "א\"ל", "רבי", "מה", "בין", "לשמו", "ושלא", "לשמו", "לאוכליו", "ושלא", "לאוכליו"]
def paragraph11 : List String := ["א\"ל", "הואיל", "וצורבא", "מרבנן", "את", "תא", "ואימא", "לך", "לשמו", "ושלא", "לשמו", "פסולו", "בגופו", "לאוכליו", "ושלא", "לאוכליו", "אין", "פסולו", "בגופו"]
def paragraph12 : List String := ["לשמו", "ושלא", "לשמו", "א\"א", "לברר", "איסורו", "לאוכליו", "ושלא", "לאוכליו", "אפשר", "לברר", "איסורו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev intrinsic (mixedPurpose : Bool) := mixedPurpose
abbrev separable (mixedPurpose : Bool) := !mixedPurpose

theorem textualCase  :
    ((words.drop 5).take 8 = ["מה", "בין", "לשמו", "ושלא", "לשמו", "לאוכליו", "ושלא", "לאוכליו"] ∧
     (words.drop 21).take 11 = ["לשמו", "ושלא", "לשמו", "פסולו", "בגופו", "לאוכליו", "ושלא", "לאוכליו", "אין", "פסולו", "בגופו"]) ∧
    (intrinsic true = true ∧ intrinsic false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 32).take 6 = ["לשמו", "ושלא", "לשמו", "א\"א", "לברר", "איסורו"] ∧
     (words.drop 38).take 6 = ["לאוכליו", "ושלא", "לאוכליו", "אפשר", "לברר", "איסורו"]) ∧
    (separable m = true ↔ intrinsic m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MixedPurposeAndMixedEaters
