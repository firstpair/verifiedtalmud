import VerifiedTalmud.Catalog
/-! 137a:12. Compare the two formulations on a candidate gleaning. Track hand picking and a reaping cause separately. Assume the two harvesting methods exhaust this restricted comparison without deciding unusual methods. -/
namespace Talmud.PickingAndTheCauseOfGleanings
open Catalog

def words : List String := ["דתניא", "(ויקרא", "יט,", "ט)", "לקט", "קצירך", "ולא", "לקט", "קיטוף", "ר'", "יוסי", "אומר", "אין", "לקט", "אלא", "הבא", "מחמת", "קציר"]

abbrev negativeTest (hand : Bool) := !hand
abbrev positiveTest (reaping : Bool) := reaping

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 1 = ["יוסי"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 5 = ["לקט", "קצירך", "ולא", "לקט", "קיטוף"] ∧
     (words.drop 9).take 9 = ["ר'", "יוסי", "אומר", "אין", "לקט", "אלא", "הבא", "מחמת", "קציר"]) ∧
    (negativeTest h = positiveTest r ↔ h ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 3 = ["ולא", "לקט", "קיטוף"] ∧
     (words.drop 12).take 6 = ["אין", "לקט", "אלא", "הבא", "מחמת", "קציר"]) ∧
    ((h || r) = true → (h && r) = false → negativeTest h = positiveTest r) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.PickingAndTheCauseOfGleanings
