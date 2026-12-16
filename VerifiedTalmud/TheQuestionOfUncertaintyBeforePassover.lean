import VerifiedTalmud.Catalog
/-! 61b:1. The question continuing from 61a provisionally associates Yosei with accepting uncertainty. Use the first festival day and the first day after it as the two exclusive endpoints. For an ordered pair of endpoints both readings keep the restriction in force before the earlier date. This formalizes the question without resolving the attribution. -/
namespace Talmud.TheQuestionOfUncertaintyBeforePassover
open Catalog

def words : List String := ["לספיקא", "ורבי", "יוסי", "סבר", "מעייל", "איניש", "נפשיה", "לספיקא"]

abbrev until127 (day start finish : Nat) (extended : Bool) := day < if extended then finish else start

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["ורבי", "יוסי"]) else
  false

theorem textualCase (d s f : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 7 = ["ורבי", "יוסי", "סבר", "מעייל", "איניש", "נפשיה", "לספיקא"]) ∧
    ((until127 d s f true ∧ ¬ until127 d s f false) ↔ s ≤ d ∧ d < f) := by
  refine ⟨by decide, ?_⟩
  simp [until127, and_comm]

theorem consequence (d s f : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 4 = ["מעייל", "איניש", "נפשיה", "לספיקא"]) ∧
    (d < s → s < f → until127 d s f false ∧ until127 d s f true) := by
  refine ⟨by decide, ?_⟩
  simp [until127]; omega

end Talmud.TheQuestionOfUncertaintyBeforePassover
