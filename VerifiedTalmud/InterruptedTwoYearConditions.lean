import VerifiedTalmud.Catalog
/-! 75b:20. Measure completed years under the two express conditions. A single completed year falls short in either example. The cited clause treats both interruptions before completion alike. This records the objection concerning an explicit term. -/
namespace Talmud.InterruptedTwoYearConditions
open Catalog

def words : List String := ["מיתיבי", "הרי", "זה", "גיטיך", "על", "מנת", "שתשמשי", "את", "אבא", "שתי", "שנים", "על", "מנת", "שתניקי", "את", "בני", "שתי", "שנים", "מת", "הבן", "או", "שאמר", "האב", "אי", "אפשי", "שתשמשני", "שלא", "בהקפדה", "אינו", "גט"]

inductive Stop171 where | sonDied | fatherDeclined deriving DecidableEq
abbrev completed171 (years : Nat) (reason : Stop171) := match reason with
  | .sonDied | .fatherDeclined => 2 ≤ years

theorem textualCase (r : Stop171) :
    ((words.drop 4).take 7 = ["על", "מנת", "שתשמשי", "את", "אבא", "שתי", "שנים"] ∧
     (words.drop 11).take 7 = ["על", "מנת", "שתניקי", "את", "בני", "שתי", "שנים"]) ∧
    (¬ completed171 1 r ∧ completed171 2 r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (y : Nat) :
    ((words.drop 18).take 12 = ["מת", "הבן", "או", "שאמר", "האב", "אי", "אפשי", "שתשמשני", "שלא", "בהקפדה", "אינו", "גט"]) ∧
    (y < 2 → ¬ completed171 y .fatherDeclined ∧ ¬ completed171 y .sonDied) := by
  refine ⟨by decide, ?_⟩
  simp [completed171]

end Talmud.InterruptedTwoYearConditions
