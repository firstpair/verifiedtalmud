import VerifiedTalmud.Catalog
/-! 56a:16. Abba Sikkara’s speech moves from illness and visits to a report of death. These are narrative stages. The speech narrows participation to students. Its explanation reflects the speaker’s belief about weight. -/
namespace Talmud.TheReportsOfIllnessAndDeath
open Catalog

def words : List String := ["א\"ל", "נקוט", "נפשך", "בקצירי", "וליתי", "כולי", "עלמא", "ולישיילו", "בך", "ואייתי", "מידי", "סריא", "ואגני", "גבך", "ולימרו", "דנח", "נפשך", "וליעיילו", "בך", "תלמידך", "ולא", "ליעול", "בך", "איניש", "אחרינא", "דלא", "לרגשן", "בך", "דקליל", "את", "דאינהו", "ידעי", "דחייא", "קליל", "ממיתא"]

abbrev account418 := ["illness","visits","reported death","students"]
abbrev admitted418 (finalStage student : Bool) := !finalStage || student

theorem textualCase  :
    ((words.drop 1).take 8 = ["נקוט", "נפשך", "בקצירי", "וליתי", "כולי", "עלמא", "ולישיילו", "בך"] ∧
     (words.drop 14).take 3 = ["ולימרו", "דנח", "נפשך"]) ∧
    (account418.take 3 = ["illness","visits","reported death"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 17).take 8 = ["וליעיילו", "בך", "תלמידך", "ולא", "ליעול", "בך", "איניש", "אחרינא"] ∧
     (words.drop 30).take 5 = ["דאינהו", "ידעי", "דחייא", "קליל", "ממיתא"]) ∧
    (admitted418 false s ≠ admitted418 true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheReportsOfIllnessAndDeath
