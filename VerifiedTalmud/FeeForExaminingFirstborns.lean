import VerifiedTalmud.Catalog
/-! 28b:17. The fee disqualifies reliance on this examiner. Expert denotes the authorized kind exemplified on 29a. Passing this condition alone does not establish a blemish. -/
namespace Talmud.FeeForExaminingFirstborns
open Catalog

def words : List String := ["מתני׳", "הנוטל", "שכר", "להיות", "רואה", "את", "הבכורות", "אין", "שוחטין", "על", "פיו", "אא\"כ", "היה", "מומחה"]

abbrev feeBar535 (paid expert : Bool) := paid && !expert

theorem textualCase  :
    ((words.drop 1).take 10 = ["הנוטל", "שכר", "להיות", "רואה", "את", "הבכורות", "אין", "שוחטין", "על", "פיו"]) ∧
    (feeBar535 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 11).take 3 = ["אא\"כ", "היה", "מומחה"]) ∧
    (feeBar535 true e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FeeForExaminingFirstborns
