import VerifiedTalmud.Catalog
import VerifiedTalmud.PositiveDutyAndTheFestivalPair
/-! 18b:14. Apply the paired-command obstruction from the shofar discussion to the High Priest. Hold the widow prohibition constant. In this comparison the additional positive restriction is present after full marriage. With betrothal only, the subsequent discussion invokes a decree on account of later relations. Adding that reason makes the prohibition of union uniform, leaving ḥalitza available in both cases. -/
namespace Talmud.OneOutcomeForTwoWidows
open Catalog

def words : List String := ["חולץ", "וחולצין", "כו':", "קא", "פסיק", "ותני", "לא", "שנא", "מן", "האירוסין", "ולא", "שנא", "מן", "הנישואין", "בשלמא", "מן", "הנישואין", "הוי", "עשה", "ולא", "תעשה"]
def context19ap1 : List String := ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה", "אלא", "מן", "האירוסין", "אמאי", "יבא", "עשה", "וידחה", "לא", "תעשה"]
def context19ap2 : List String := ["גזירה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"]


open PositiveDutyAndTheFestivalPair
def barsUnion (married decree : Bool) := blocked married true || decree

theorem pairedRestriction (m : Bool) :
    ((context19ap1.drop 0).take 6 = ["ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה"] ∧
     (words.drop 14).take 7 = ["בשלמא", "מן", "הנישואין", "הוי", "עשה", "ולא", "תעשה"]) ∧
    (barsUnion m false ≠ barsUnion false false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem remainingCase (m : Bool) :
    ((context19ap1.drop 6).take 4 = ["אלא", "מן", "האירוסין", "אמאי"] ∧
     (context19ap2.drop 0).take 6 = ["גזירה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה"] ∧
     (words.drop 6).take 8 = ["לא", "שנא", "מן", "האירוסין", "ולא", "שנא", "מן", "הנישואין"]) ∧
    (barsUnion m true = true ∧ (barsUnion m true ≠ barsUnion m false ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OneOutcomeForTwoWidows
