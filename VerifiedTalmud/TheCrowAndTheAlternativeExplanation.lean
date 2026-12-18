import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.PracticeAndIntentInTheDisputeOfNimos
/-! 10b:8. The alternative at 10b:6–8 concerns Rabbi Eliezer. Compare treating signs as sufficient against treating prohibition as supplying intent. Assume prohibition in both examples. For a crow with indicators, the proposed reading of Rabbi Eliezer includes even an inadvertent act. Nimos still excludes deliberate practice without intent to eat. Compare only the intent condition. -/
namespace Talmud.TheCrowAndTheAlternativeExplanation
open Catalog

def words : List String := ["וכי", "תימא", "אי", "משום", "סימני", "טהרה", "מאי", "איריא", "להתלמד", "אפי'", "להתעסק", "נמי", "אין", "הכי", "נמי", "ומשום", "נימוס"]

abbrev signs1509 (intent signs : Bool) := intent || signs
abbrev prior1509 := Talmud.PracticeAndIntentInTheDisputeOfNimos.counts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 4 = ["אי", "משום", "סימני", "טהרה"]) else
  if p = «nimos-bekhorot-10b» then decide ((words.drop 16).take 1 = ["נימוס"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «nimos-bekhorot-10b» = true ∧
     (words.drop 2).take 10 = ["אי", "משום", "סימני", "טהרה", "מאי", "איריא", "להתלמד", "אפי'", "להתעסק", "נמי"]) ∧
    (signs1509 i s ≠ prior1509 i true true ↔ i = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «nimos-bekhorot-10b» = true ∧
     (words.drop 12).take 5 = ["אין", "הכי", "נמי", "ומשום", "נימוס"]) ∧
    (signs1509 i true ≠ prior1509 i true false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheCrowAndTheAlternativeExplanation
