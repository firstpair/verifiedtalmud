import VerifiedTalmud.Catalog
/-! 6a:11. Model the question’s premise that prior testimony already establishes the independent bar to teruma. Compare only earlier and later testimony. Escaping this objection does not establish the remaining argument. -/
namespace Talmud.TheWitnessTimingQuestionBeforeDrinking
open Catalog

def words : List String := ["ואנהר", "לן", "עיינין", "ממתני'", "דקתני", "ושבאו", "לה", "עדים", "שהיא", "טמאה", "דאתו", "עדים", "אימת", "אי", "נימא", "מקמי", "דתשתי", "זונה", "היא"]

inductive Arrival where | before | after deriving DecidableEq
abbrev addsInformation (alreadyExcluded : Bool) := !alreadyExcluded
abbrev independentlyExcluded (a : Arrival) := a == .before

theorem textualCase  :
    ((words.drop 5).take 5 = ["ושבאו", "לה", "עדים", "שהיא", "טמאה"] ∧
     (words.drop 10).take 9 = ["דאתו", "עדים", "אימת", "אי", "נימא", "מקמי", "דתשתי", "זונה", "היא"]) ∧
    (independentlyExcluded .before = true ∧ addsInformation (independentlyExcluded .before) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Arrival) :
    ((words.drop 10).take 3 = ["דאתו", "עדים", "אימת"] ∧
     (words.drop 15).take 4 = ["מקמי", "דתשתי", "זונה", "היא"]) ∧
    (addsInformation (independentlyExcluded a) = true ↔ a = .after) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheWitnessTimingQuestionBeforeDrinking
