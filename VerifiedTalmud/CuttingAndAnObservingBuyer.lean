import VerifiedTalmud.Catalog
/-! 94a:3–4. In the announcement setting, assume the subsequent buyer can recognize a distinctive cut by the recipient. The resale concern in that explanation depends on loss of this signal. In the second setting the relevant risk is that an observer of the handover of a cut thigh will infer permission to buy it. Treat these as two separate explanations. -/
namespace Talmud.CuttingAndAnObservingBuyer
open Catalog

def paragraph3 : List String := ["איבעית", "אימא", "במקום", "שמכריזין", "חיתוכא", "דעובד", "כוכבים", "מידע", "ידיע"]
def paragraph4 : List String := ["ואיבעית", "אימא", "במקום", "שאין", "מכריזין", "גזירה", "שמא", "יתננה", "לו", "בפני", "ישראל", "אחר"]

def words : List String := paragraph3 ++ paragraph4
def mistaken (announcements visibleOrigin witness : Bool) :=
  (announcements && !visibleOrigin) || (!announcements && witness)

theorem textualCase (origin witness : Bool) :
    ((words.drop 2).take 7 = ["במקום", "שמכריזין", "חיתוכא", "דעובד", "כוכבים", "מידע", "ידיע"]) ∧
    (mistaken true origin witness = true ↔ origin = false) := by
  refine ⟨by decide, ?_⟩
  cases origin <;> cases witness <;> decide

theorem consequence (origin witness : Bool) :
    ((words.drop 11).take 10 = ["במקום", "שאין", "מכריזין", "גזירה", "שמא", "יתננה", "לו", "בפני", "ישראל", "אחר"]) ∧
    (mistaken false origin witness = true ↔ witness = true) := by
  refine ⟨by decide, ?_⟩
  cases origin <;> cases witness <;> decide

end Talmud.CuttingAndAnObservingBuyer
