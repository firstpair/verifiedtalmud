import VerifiedTalmud.Catalog
/-! 12a:5. Group the later rites together. In these mixed cases false indicates the time intention and true the wrong designation. Restrict to the two named offerings. Avoiding this defect alone leaves the time intention to be considered separately. -/
namespace Talmud.MixedIntentInTheMealOfferingService
open Catalog

def words : List String := ["מנחת", "חוטא", "ומנחת", "קנאות", "שקמצן", "שלא", "לשמן", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו", "או", "שקמץ", "חוץ", "לזמנו", "נתן", "בכלי", "והוליך", "והקטיר", "שלא", "לשמן", "או", "שקמץ", "ונתן", "בכלי", "והוליך", "והקטיר", "שלא", "לשמן", "זהו", "שלא", "קרב", "המתיר", "כמצותו"]

abbrev wrongPurpose (first later : Bool) := first || later

theorem textualCase  :
    ((words.drop 0).take 13 = ["מנחת", "חוטא", "ומנחת", "קנאות", "שקמצן", "שלא", "לשמן", "נתן", "בכלי", "והוליך", "והקטיר", "חוץ", "לזמנו"] ∧
     (words.drop 13).take 10 = ["או", "שקמץ", "חוץ", "לזמנו", "נתן", "בכלי", "והוליך", "והקטיר", "שלא", "לשמן"]) ∧
    (wrongPurpose true false = true ∧ wrongPurpose false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 23).take 13 = ["או", "שקמץ", "ונתן", "בכלי", "והוליך", "והקטיר", "שלא", "לשמן", "זהו", "שלא", "קרב", "המתיר", "כמצותו"]) ∧
    (wrongPurpose a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MixedIntentInTheMealOfferingService
