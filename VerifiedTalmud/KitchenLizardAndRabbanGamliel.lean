import VerifiedTalmud.Catalog
/-! 88b:11–13. The flags mark that the kitchen was hot and that the lizard quivered after cold water was poured on it. Quivering showed it was alive when it fell. Rabban Gamliel is not named: the catalog has three entries and the passage does not settle which. Ranks 0, 1 and 2 stand for the king, the queen and Rabban Gamliel; each depended on the next, so the king on Rabban Gamliel. -/
namespace Talmud.KitchenLizardAndRabbanGamliel
open Catalog

def paragraph11 : List String := ["ושוב", "פעם", "אחת", "נמצאת", "הלטאה", "בבית", "המטבחים", "ובקשו", "לטמא", "כל", "הסעודה", "כולה", "באו", "ושאלו", "את", "המלך", "אמר", "להם", "לכו", "ושאלו", "את", "המלכה", "באו", "ושאלו", "את", "המלכה", "אמרה", "להם", "לכו", "ושאלו", "את", "רבן", "גמליאל"]
def paragraph12 : List String := ["באו", "ושאלו", "אותו", "אמר", "להם", "בית", "המטבחים", "רותח", "או", "צונן", "אמרו", "לו", "רותח", "אמר", "להם", "לכו", "והטילו", "עליה", "כוס", "של", "צונן", "הלכו", "והטילו", "עליה", "כוס", "של", "צונן", "וריחשה", "וטהר", "ר\"ג", "כל", "הסעודה", "כולה"]
def paragraph13 : List String := ["נמצא", "מלך", "תלוי", "במלכה", "ונמצאת", "מלכה", "תלויה", "בר\"ג", "נמצאת", "כל", "הסעודה", "תלויה", "בר\"ג:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev pure (kitchenHot quivered : Bool) : Bool := kitchenHot && quivered
abbrev dependsOn (a b : Nat) : Bool := decide (a < b)

theorem textualCase (h : Bool) :
    ((words.drop 60).take 2 = ["וריחשה", "וטהר"]) ∧
    (pure true true = true ∧ pure h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    ((words.drop 66).take 4 = ["נמצא", "מלך", "תלוי", "במלכה"]) ∧
    (dependsOn 0 1 = true ∧ dependsOn 1 2 = true ∧ dependsOn 0 2 = true ∧ dependsOn 2 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KitchenLizardAndRabbanGamliel
