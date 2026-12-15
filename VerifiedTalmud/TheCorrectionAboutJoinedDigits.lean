import VerifiedTalmud.Catalog
/-! 45a:6–7. Fix the configuration above the joint described in the question. The objection treats separation as restoring fitness. The corrected case leaves the digits joined. The test is confined to the joined-digit ground and does not rule out independent grounds of disqualification. -/
namespace Talmud.TheCorrectionAboutJoinedDigits
open Catalog

def paragraph6 : List String := ["אצבעותיו", "מורכבות", "זו", "על", "גב", "זו", "או", "קלוטות:", "ת\"ר", "(ויקרא", "כא,", "יט)", "שבר", "יד", "אין", "לי", "אלא", "שבר", "יד"]
def paragraph7 : List String := ["אצבעות", "מורכבות", "(למעלה)", "או", "קלוטות", "למעלה", "מן", "הפרק", "וחתכן", "והאמרת", "כשר", "אלא", "ולא", "חתכן", "מנין", "ת\"ל", "או", "שבר", "יד:"]

def words : List String := paragraph6 ++ paragraph7
abbrev disqualified77 (joined separated : Bool) := joined && !separated

theorem textualCase (s : Bool) :
    ((words.drop 23).take 7 = ["קלוטות", "למעלה", "מן", "הפרק", "וחתכן", "והאמרת", "כשר"] ∧
     (words.drop 30).take 4 = ["אלא", "ולא", "חתכן", "מנין"]) ∧
    (disqualified77 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (j : Bool) :
    ((words.drop 28).take 10 = ["והאמרת", "כשר", "אלא", "ולא", "חתכן", "מנין", "ת\"ל", "או", "שבר", "יד:"]) ∧
    ((disqualified77 j false ≠ disqualified77 j true) ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TheCorrectionAboutJoinedDigits
