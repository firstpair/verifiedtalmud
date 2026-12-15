import VerifiedTalmud.Catalog
/-! 70a:17–18. The bull and the outside goat. The pairs count the seven lambs, bull and goat described in the edition, excluding the daily offerings themselves. Only the bull moves to the morning. Both proposed schedules account for all nine animals. The passage presents a dilemma. -/
namespace Talmud.BullBetweenLambsAndGoat
open Catalog

def paragraph17 : List String := ["גמ׳", "איבעיא", "להו", "היכי", "קאמר", "עם", "תמיד", "של", "שחר", "היו", "קרבין", "ופר", "העולה", "ושעיר", "הנעשה", "בחוץ", "עם", "תמיד", "של", "בין", "הערבים"]
def paragraph18 : List String := ["או", "דילמא", "הכי", "קאמר", "עם", "תמיד", "של", "שחר", "היו", "קרבין", "ופר", "העולה", "בהדייהו", "ושעיר", "הנעשה", "בחוץ", "עם", "תמיד", "של", "בין", "הערבים"]

def words : List String := paragraph17 ++ paragraph18
abbrev schedule (morningBull : Bool) : Nat × Nat := if morningBull then (8,1) else (7,2)

theorem textualCase  :
    ((words.drop 11).take 10 = ["ופר", "העולה", "ושעיר", "הנעשה", "בחוץ", "עם", "תמיד", "של", "בין", "הערבים"]) ∧
    (schedule false = (7,2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 31).take 3 = ["ופר", "העולה", "בהדייהו"] ∧
     (words.drop 13).take 8 = ["ושעיר", "הנעשה", "בחוץ", "עם", "תמיד", "של", "בין", "הערבים"]) ∧
    (schedule true = (8,1) ∧ (schedule m).1 + (schedule m).2 = 9) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BullBetweenLambsAndGoat
