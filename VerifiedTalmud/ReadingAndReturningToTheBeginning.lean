import VerifiedTalmud.Catalog
/-! 23a:13. The text assigns reading to the first judge and counting to the second in consecutive clauses. A distinct third speaker follows the count. This checks the literary sequence of roles. The instruction to return to the beginning of the reading occurs exactly twice. The second occurrence comes immediately after the condition that the reader did not time the reading precisely. -/
namespace Talmud.ReadingAndReturningToTheBeginning
open Catalog

def words : List String := ["והקורא", "קורא", "כו':", "תנו", "רבנן", "הגדול", "שבדיינין", "קורא", "השני", "מונה", "והשלישי", "אומר", "הכהו", "בזמן", "שמכה", "מרובה", "מאריך", "בזמן.", "שמכה", "מועטת", "מקצר", "והא", "אנן", "תנן", "חוזר", "לתחלת", "המקרא", "מצוה", "לצמצם", "ואי", "לא", "צמצם", "חוזר", "לתחלת", "המקרא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 5).take 3 = ["הגדול", "שבדיינין", "קורא"] ∧
     (words.drop 8).take 2 = ["השני", "מונה"] ∧
     (words.drop 10).take 2 = ["והשלישי", "אומר"]) ∧
    (5 + 3 = 8 ∧ 8 + 2 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 6 = ["והא", "אנן", "תנן", "חוזר", "לתחלת", "המקרא"] ∧
     (words.drop 27).take 8 = ["מצוה", "לצמצם", "ואי", "לא", "צמצם", "חוזר", "לתחלת", "המקרא"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 3 = 27 ∧ hits.getLast? = some (29 + 3)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadingAndReturningToTheBeginning
