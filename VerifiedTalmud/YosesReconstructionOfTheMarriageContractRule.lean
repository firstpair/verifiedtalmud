import VerifiedTalmud.Catalog
/-! 7b:8. Assume the lack of admission described at the outset. In these two cases neither party receives the contract. Classify the three statuses in the reconstructed text. The final restatement can then agree with both clauses. -/
namespace Talmud.YosesReconstructionOfTheMarriageContractRule
open Catalog

def words : List String := ["שטר", "כתובה", "כולה", "רבי", "יוסי", "וחסורי", "מחסרא", "והכי", "קתני", "אין", "הבעל", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה", "בד\"א", "שנתארמלה", "או", "שנתגרשה", "אבל", "עודה", "תחת", "בעלה", "יחזיר", "לאשה", "שר\"י", "אומר", "עודה", "תחת", "בעלה", "יחזיר", "לאשה", "נתארמלה", "או", "שנתגרשה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]

inductive Status where | married | widowed | divorced deriving DecidableEq
abbrev returnToWife (s : Status) := s = .married

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 9 = ["אין", "הבעל", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"] ∧
     (words.drop 19).take 3 = ["שנתארמלה", "או", "שנתגרשה"]) ∧
    (¬ returnToWife .widowed ∧ ¬ returnToWife .divorced) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Status) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 6 = ["אבל", "עודה", "תחת", "בעלה", "יחזיר", "לאשה"]) ∧
    (¬ returnToWife s ↔ s = .widowed ∨ s = .divorced) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YosesReconstructionOfTheMarriageContractRule
