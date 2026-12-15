import VerifiedTalmud.Catalog
/-! 46b:13. In the remarriage case a report from an otherwise excluded source can be used once identification is established. The third flag marks the stated leniency. No. It applies to transmission of the report, leaving the initial identification requirement in force. -/
namespace Talmud.IdentificationBeforeRelaxedTestimony
open Catalog

def words : List String := ["ומי", "אחמירו", "והא", "תנן", "הוחזקו", "להיות", "משיאים", "עד", "מפי", "עד", "מפי", "אשה", "מפי", "עבד", "מפי", "שפחה", "כי", "אקילו", "רבנן", "בסופה", "בתחלתה", "לא", "אקילו", "רבנן"]

abbrev usable (identified ordinarySource : Bool) (relaxed : Bool) := identified && (ordinarySource || relaxed)

theorem textualCase (i : Bool) :
    ((words.drop 4).take 6 = ["הוחזקו", "להיות", "משיאים", "עד", "מפי", "עד"]) ∧
    (usable i false true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 16).take 8 = ["כי", "אקילו", "רבנן", "בסופה", "בתחלתה", "לא", "אקילו", "רבנן"]) ∧
    (usable false s r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.IdentificationBeforeRelaxedTestimony
