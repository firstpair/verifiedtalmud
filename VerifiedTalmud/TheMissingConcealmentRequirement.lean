import VerifiedTalmud.Catalog
/-! 31b:7. Assume the other elements of the obligation. In the comparison cases concealment requires lack of awareness. For the oath of testimony the baraita removes that restriction. Compare the two mental states with the qualifying act present. This equality concerns the stated obligation alone. -/
namespace Talmud.TheMissingConcealmentRequirement
open Catalog

def words : List String := ["וחייבין", "על", "זדון", "השבועה:", "מנהני", "מילי", "דתנו", "רבנן", "בכולן", "נאמר", "בהן", "ונעלם", "וכאן", "לא", "נאמר", "בה", "ונעלם", "לחייב", "על", "המזיד", "כשוגג:"]

def liable (testimony knowing oath : Bool) := oath && (testimony || !knowing)

theorem textualCase (aware sworn : Bool) :
    ((words.drop 0).take 4 = ["וחייבין", "על", "זדון", "השבועה:"] ∧
     (words.drop 8).take 9 = ["בכולן", "נאמר", "בהן", "ונעלם", "וכאן", "לא", "נאמר", "בה", "ונעלם"]) ∧
    (liable true aware sworn ≠ liable false aware sworn ↔ aware = true ∧ sworn = true) := by
  refine ⟨by decide, ?_⟩
  cases aware <;> cases sworn <;> decide

theorem consequence (testimony : Bool) :
    ((words.drop 17).take 4 = ["לחייב", "על", "המזיד", "כשוגג:"]) ∧
    (liable testimony true true = liable testimony false true ↔ testimony = true) := by
  refine ⟨by decide, ?_⟩
  cases testimony <;> decide

end Talmud.TheMissingConcealmentRequirement
