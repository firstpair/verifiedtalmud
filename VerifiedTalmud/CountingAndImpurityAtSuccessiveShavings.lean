import VerifiedTalmud.Catalog
/-! 60a:9–10. The initial birds are not repeated. Distinguish the two later bird sin-offerings by the uncertainty they address, counting after purification and possible nazirite impurity. The labels record the specific assignments in these clauses. They do not list every additional offering brought at a stage. -/
namespace Talmud.CountingAndImpurityAtSuccessiveShavings
open Catalog

def paragraph9 : List String := ["תגלחת", "שניה", "ושלישית", "ציפורין", "לא", "צריך", "דהא", "עביד", "מאי", "איכא", "דילמא", "ודאי", "מוחלט", "הוא", "חדא", "לספק", "ספרו"]
def paragraph10 : List String := ["וחדא", "לספק", "טומאתו", "תגלחת", "רביעית", "מביא", "קרבן", "טהרה", "ומתני"]

def words : List String := paragraph9 ++ paragraph10
abbrev purpose1454 (n : Nat) := if n = 2 then some "counting" else if n = 3 then some "impurity" else if n = 4 then some "purity" else none

theorem textualCase  :
    ((words.drop 0).take 8 = ["תגלחת", "שניה", "ושלישית", "ציפורין", "לא", "צריך", "דהא", "עביד"] ∧
     (words.drop 14).take 3 = ["חדא", "לספק", "ספרו"] ∧
     (words.drop 17).take 3 = ["וחדא", "לספק", "טומאתו"]) ∧
    (purpose1454 2 = some "counting" ∧ purpose1454 3 = some "impurity" ∧ purpose1454 2 ≠ purpose1454 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 20).take 6 = ["תגלחת", "רביעית", "מביא", "קרבן", "טהרה", "ומתני"]) ∧
    (purpose1454 n = some "purity" ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  by_cases h : n = 4
  · simp [h,purpose1454]
  · simp [purpose1454,h]
    split <;> simp

end Talmud.CountingAndImpurityAtSuccessiveShavings
