import VerifiedTalmud.Catalog
/-! 105b:18. Abaye reports his first explanation and the correction by the unnamed Master. Hold the practice constant and compare the two stated reasons without inferring a general safety rule. -/
namespace Talmud.AbayesRevisedExplanationForPouringOffWater
open Catalog

def words : List String := ["ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דשדי", "מיא", "מפומא", "דחצבא", "משום", "ציבתא", "אמר", "לי", "מר", "משום", "דאיכא", "מים", "הרעים"]

abbrev reporter := «abaye»
inductive Reason where | twigs | foulWater deriving DecidableEq
abbrev explanation (after : Bool) := if after then Reason.foulWater else .twigs

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["ואמר", "אביי", "מריש", "הוה", "אמינא"] ∧
     (words.drop 10).take 2 = ["משום", "ציבתא"] ∧
     (words.drop 12).take 7 = ["אמר", "לי", "מר", "משום", "דאיכא", "מים", "הרעים"]) ∧
    (reporter = «abaye» ∧ (explanation a = .twigs ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 10).take 2 = ["משום", "ציבתא"] ∧
     (words.drop 12).take 7 = ["אמר", "לי", "מר", "משום", "דאיכא", "מים", "הרעים"]) ∧
    (explanation true = .foulWater ∧ explanation true ≠ explanation false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesRevisedExplanationForPouringOffWater
