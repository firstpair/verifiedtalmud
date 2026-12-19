import VerifiedTalmud.Catalog
/-! 26b:7–8. Restrict the younger class to the interval where the Rabbis make the fine available while sale is still possible. The older class is the subsequent fine-eligible stage. For the relevant minor marriage and subsequent adulthood, refusal and ḥalitza exclude each other. Assume the other prerequisites of each procedure. -/
namespace Talmud.OverlapAndExclusiveAgeRights
open Catalog

def paragraph7 : List String := ["קנס", "אין", "מכר", "לא", "אימא", "אף", "קנס", "במקום", "מכר:"]
def paragraph8 : List String := ["מתני׳", "כל", "מקום", "שיש", "מיאון", "אין", "חליצה", "וכל", "מקום", "שיש", "חליצה", "אין", "מיאון:"]

def words : List String := paragraph7 ++ paragraph8
inductive Stage where
  | younger | older
  deriving DecidableEq
def fineRight (_stage : Stage) := true
def saleRight (s : Stage) := decide (s = .younger)
def refusal (s : Stage) := decide (s = .younger)
def releaseRite (s : Stage) := decide (s = .older)

theorem textualCase (s : Stage) :
    ((words.drop 0).take 9 = ["קנס", "אין", "מכר", "לא", "אימא", "אף", "קנס", "במקום", "מכר:"]) ∧
    ((fineRight s = true ∧ saleRight s = true) ↔ s = .younger) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Stage) :
    ((words.drop 10).take 6 = ["כל", "מקום", "שיש", "מיאון", "אין", "חליצה"] ∧
     (words.drop 16).take 6 = ["וכל", "מקום", "שיש", "חליצה", "אין", "מיאון:"]) ∧
    (refusal s = true ↔ releaseRite s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OverlapAndExclusiveAgeRights
