import VerifiedTalmud.Catalog
/-! 75b:12–13. Model the teaching’s three descriptions as overlapping predicates. Hold the unwitnessed loan and household control fixed while varying the interpretation of acquiring a master. Let a, b and d stand for the three proposed examples. Keep the readings separate. -/
namespace Talmud.ThreeReadingsOfAcquiringAMaster
open Catalog

def paragraph12 : List String := ["תנו", "רבנן", "שלשה", "צועקין", "ואינן", "נענין", "ואלו", "הן", "מי", "שיש", "לו", "מעות", "ומלוה", "אותן", "שלא", "בעדים", "והקונה", "אדון", "לעצמו", "ומי", "שאשתו", "מושלת", "עליו"]
def paragraph13 : List String := ["קונה", "אדון", "לעצמו", "מאי", "היא", "איכא", "דאמרי", "תולה", "נכסיו", "בנכרי", "איכא", "דאמרי", "הכותב", "נכסיו", "לבניו", "בחייו", "איכא", "דאמרי", "דביש", "ליה", "בהא", "מתא", "ולא", "אזיל", "למתא", "אחריתא"]

def words : List String := paragraph12 ++ paragraph13
abbrev listed1950 (loan control master : Bool) := loan || control || master

theorem textualCase (l c a b : Bool) :
    ((words.drop 2).take 4 = ["שלשה", "צועקין", "ואינן", "נענין"] ∧
     (words.drop 16).take 3 = ["והקונה", "אדון", "לעצמו"] ∧
     (words.drop 23).take 5 = ["קונה", "אדון", "לעצמו", "מאי", "היא"]) ∧
    (listed1950 l c a ≠ listed1950 l c b ↔ l = false ∧ c = false ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> cases a <;> cases b <;> decide

theorem consequence (l c a b d : Bool) :
    ((words.drop 30).take 3 = ["תולה", "נכסיו", "בנכרי"] ∧
     (words.drop 35).take 4 = ["הכותב", "נכסיו", "לבניו", "בחייו"] ∧
     (words.drop 41).take 8 = ["דביש", "ליה", "בהא", "מתא", "ולא", "אזיל", "למתא", "אחריתא"]) ∧
    ((listed1950 l c a && listed1950 l c b && listed1950 l c d) = listed1950 l c (a && b && d)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> cases a <;> cases b <;> cases d <;> decide

end Talmud.ThreeReadingsOfAcquiringAMaster
