import VerifiedTalmud.Catalog
/-! 28a:1. Hold the other requirements in a separate variable. A test taking place says nothing about its outcome. A similar offense by the husband precludes the test even if all remaining requirements hold. -/
namespace Talmud.TheHusbandsPrerequisiteForTheWaterTest
open Catalog

def words : List String := ["דאי", "אית", "ביה", "עון", "בדקי", "ליה", "מיא", "כי", "אית", "ביה", "עון", "בדידיה", "מי", "בדקי", "לה", "מיא", "לדידה", "והא", "תניא", "(במדבר", "ה,", "לא)", "ונקה", "האיש", "מעון", "והאשה", "ההיא", "תשא", "את", "עונה", "בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו", "אין", "האיש", "מנוקה", "מעון", "אין", "המים", "בודקין", "את", "אשתו"]

abbrev tested (similarFault otherConditions : Bool) := !similarFault && otherConditions

theorem textualCase (c : Bool) :
    ((words.drop 30).take 8 = ["בזמן", "שהאיש", "מנוקה", "מעון", "המים", "בודקין", "את", "אשתו"]) ∧
    (tested false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (f c : Bool) :
    ((words.drop 38).take 9 = ["אין", "האיש", "מנוקה", "מעון", "אין", "המים", "בודקין", "את", "אשתו"]) ∧
    (¬ (f = true ∧ tested f c = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.TheHusbandsPrerequisiteForTheWaterTest
