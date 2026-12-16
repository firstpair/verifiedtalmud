import VerifiedTalmud.Catalog
/-! 97b:10. Fix the shared desire for redemption and track the stated obstacle separately. In this model judgment can still delay those awaiting it. Isaiah supplies the premise that waiting itself merits reward. Delay and qualification for reward can thus hold together. -/
namespace Talmud.WaitingDespiteTheDelay
open Catalog

def words : List String := ["וכי", "מאחר", "שאנו", "מחכים", "והוא", "מחכה", "מי", "מעכב", "מדת", "הדין", "מעכבת", "וכי", "מאחר", "שמדת", "הדין", "מעכבת", "אנו", "למה", "מחכין", "לקבל", "שכר", "שנאמר", "(ישעיהו", "ל,", "יח)", "אשרי", "כל", "חוכי", "לו"]

abbrev delayed232 (judgment waiting : Bool) := judgment && waiting
abbrev reward232 (waiting : Bool) := waiting = true

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 22).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 6).take 5 = ["מי", "מעכב", "מדת", "הדין", "מעכבת"]) ∧
    (delayed232 j true = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 19).take 2 = ["לקבל", "שכר"] ∧
     (words.drop 22).take 7 = ["(ישעיהו", "ל,", "יח)", "אשרי", "כל", "חוכי", "לו"]) ∧
    ((delayed232 j true = true ∧ reward232 true) ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.WaitingDespiteTheDelay
