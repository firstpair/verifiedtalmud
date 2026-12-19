import VerifiedTalmud.Catalog
/-! 35b:4. Lest a sage dissolve her vow. The vow must be detailed. -/
namespace Talmud.VowMustBeDetailed
open Catalog

def words : List String := ["וניחוש", "דלמא", "אזלה", "לגבי", "חכם", "ושרי", "לה", "קסבר", "צריך", "לפרט", "את", "הנדר"]

abbrev dissolvedWithoutDetail4442 (mustDetail : Bool) : Bool := !mustDetail

theorem textualCase  :
    ((words.drop 0).take 7 = ["וניחוש", "דלמא", "אזלה", "לגבי", "חכם", "ושרי", "לה"]) ∧
    (dissolvedWithoutDetail4442 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["קסבר", "צריך", "לפרט", "את", "הנדר"]) ∧
    (dissolvedWithoutDetail4442 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowMustBeDetailed
