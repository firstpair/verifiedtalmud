import VerifiedTalmud.Catalog
/-! 93b:7–8. The flag represents the extra opening in the reported dietary classification. Compare the two versions for every position and both values of the condition. -/
namespace Talmud.TwoAccountsOfTheThreePositions
open Catalog

def paragraph7 : List String := ["רישא", "בכיבשא", "אותביה", "אבית", "השחיטה", "דייב", "דמא", "ושרי", "אצדדין", "מיקפא", "קפי", "ואסור", "אותביה", "אנחיריה", "דץ", "ביה", "מידי", "שרי", "ואי", "לא", "אסיר"]
def paragraph8 : List String := ["איכא", "דאמרי", "אנחיריה", "ואבית", "השחיטה", "דאיב", "אצדדין", "אי", "דץ", "ביה", "מידי", "שרי", "ואי", "לא", "אסיר"]

def words : List String := paragraph7 ++ paragraph8
inductive Position56 where | base | side | nose deriving DecidableEq
open Position56
abbrev first56 (p : Position56) (openPath : Bool) := p = base ∨ (p = nose ∧ openPath = true)
abbrev second56 (p : Position56) (openPath : Bool) := p ≠ side ∨ openPath = true

theorem textualCase (p : Position56) :
    ((words.drop 3).take 5 = ["אבית", "השחיטה", "דייב", "דמא", "ושרי"] ∧
     (words.drop 8).take 4 = ["אצדדין", "מיקפא", "קפי", "ואסור"] ∧
     (words.drop 13).take 8 = ["אנחיריה", "דץ", "ביה", "מידי", "שרי", "ואי", "לא", "אסיר"]) ∧
    ((first56 p true ∧ ¬ first56 p false) ↔ p = nose) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Position56) (b : Bool) :
    ((words.drop 23).take 13 = ["אנחיריה", "ואבית", "השחיטה", "דאיב", "אצדדין", "אי", "דץ", "ביה", "מידי", "שרי", "ואי", "לא", "אסיר"]) ∧
    ((second56 p b ∧ ¬ first56 p b) ↔ (p = nose ∧ b = false) ∨ (p = side ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.TwoAccountsOfTheThreePositions
