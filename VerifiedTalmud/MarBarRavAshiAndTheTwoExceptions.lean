import VerifiedTalmud.Catalog
/-! 60b:10. Distinguish death from weaning in the passage. The stricter position changes the answer in the former alone. In this two-case comparison permission determines both the circumstance and the less restrictive position. A prohibition alone does not identify the position. -/
namespace Talmud.MarBarRavAshiAndTheTwoExceptions
open Catalog

def words : List String := ["אמרי", "ליה", "לאו", "אדעתין", "והלכתא", "מת", "מותר", "גמלתו", "אסור", "מר", "בר", "רב", "אשי", "אמר", "אפילו", "מת", "נמי", "אסור", "דלמא", "קטלה", "ליה", "ואזלא", "ומינסבא", "הוה", "עובדא", "וחנקתיה", "ולא", "היא", "ההיא", "שוטה", "הואי", "דלא", "עבדי", "נשי", "דחנקן", "בנייהו:"]

def allowed (strict death : Bool) := death && !strict

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 9).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 4).take 5 = ["והלכתא", "מת", "מותר", "גמלתו", "אסור"] ∧
     (words.drop 14).take 4 = ["אפילו", "מת", "נמי", "אסור"]) ∧
    (allowed false d ≠ allowed true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 7).take 2 = ["גמלתו", "אסור"] ∧
     (words.drop 9).take 9 = ["מר", "בר", "רב", "אשי", "אמר", "אפילו", "מת", "נמי", "אסור"]) ∧
    (allowed s d = true ↔ s = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.MarBarRavAshiAndTheTwoExceptions
