import VerifiedTalmud.Catalog
/-! 49b:11. Hold the ordinary inferior grade fixed. The proposed exception would upgrade just this claim to intermediate land. The answer rejects that exception. Compare the two rules within the orphan estate case. -/
namespace Talmud.TheProposedExceptionForRemarriage
open Catalog

def words : List String := ["לעולם", "מיתמי", "וכתובת", "אשה", "איצטריכא", "ליה", "ס\"ד", "אמינא", "משום", "חינא", "אקילו", "רבנן", "גבה", "קמ\"ל"]

abbrev intermediate1276 (exception ketubah : Bool) := exception = true ∧ ketubah = true

theorem textualCase  :
    ((words.drop 0).take 6 = ["לעולם", "מיתמי", "וכתובת", "אשה", "איצטריכא", "ליה"]) ∧
    (intermediate1276 true true ∧ ¬ intermediate1276 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    ((words.drop 6).take 8 = ["ס\"ד", "אמינא", "משום", "חינא", "אקילו", "רבנן", "גבה", "קמ\"ל"]) ∧
    ((intermediate1276 true k ∧ ¬ intermediate1276 false k) ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheProposedExceptionForRemarriage
