import VerifiedTalmud.Catalog
/-! 20a:9. The objection reads pressure impurity as exclusive. That combination is inconsistent with the implication cited from the Mishnah. Reading also removes the exclusion and forces the second susceptibility under the cited rule. -/
namespace Talmud.TheMatAndTwoKindsOfImpurity
open Catalog

def words : List String := ["מדרס", "אין", "טמא", "מת", "לא", "והא", "אנן", "תנן", "כל", "המטמא", "מדרס", "מטמא", "טמא", "מת", "אימא", "אף", "מדרס"]

abbrev inclusion66 (pressure corpse : Bool) := pressure = true → corpse = true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מדרס", "אין", "טמא", "מת", "לא"] ∧
     (words.drop 8).take 6 = ["כל", "המטמא", "מדרס", "מטמא", "טמא", "מת"]) ∧
    (¬ inclusion66 true false ∧ inclusion66 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 14).take 3 = ["אימא", "אף", "מדרס"]) ∧
    (inclusion66 true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheMatAndTwoKindsOfImpurity
