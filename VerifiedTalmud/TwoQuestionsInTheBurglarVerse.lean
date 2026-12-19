import VerifiedTalmud.Catalog
/-! 72b:6–8. Compare an owner-only interpretation with the baraita’s pursuer classification in the case it discusses. Track the textual scope alone. The objection invokes the homicide verse. The reply at 72b:9 treats its repeated verb as particular to that case. Without generalization, a separate local basis remains necessary. -/
namespace Talmud.TwoQuestionsInTheBurglarVerse
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "(שמות", "כב,", "א)", "והוכה", "בכל", "אדם", "ומת", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "בשלמא", "והוכה", "בכל", "אדם", "איצטריך", "סד\"א", "בעל", "הבית", "הוא", "דקים", "(להו)", "דאין", "אדם", "מעמיד", "עצמו", "על", "ממונו", "אבל", "אחר", "לא"]
def paragraph7 : List String := ["קמ\"ל", "דרודף", "הוא", "ואפילו", "אחר", "נמי", "אלא", "ומת", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "למה", "לי"]
def paragraph8 : List String := ["מרוצח", "נפקא", "דתניא", "(במדבר", "לה,", "כא)", "מות", "יומת", "המכה", "רוצח", "הוא", "אין", "לי", "אלא", "במיתה", "האמורה", "בו", "ומנין", "שאם", "אי", "אתה", "יכול", "להמיתו", "במיתה", "הכתובה", "בו", "שאתה", "רשאי", "להמיתו", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "ת\"ל", "מות", "יומת", "מ\"מ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context72bp9 : List String := ["שאני", "התם", "דאמר", "קרא", "מות", "יומת"]
def scope (owner pursuer : Bool) := owner || pursuer
def follows (here other extendRule : Bool) := here || (other && extendRule)

theorem textualCase (owner : Bool) :
    ((words.drop 5).take 3 = ["והוכה", "בכל", "אדם"] ∧
     (words.drop 20).take 4 = ["בעל", "הבית", "הוא", "דקים"] ∧
     (words.drop 31).take 3 = ["אבל", "אחר", "לא"] ∧
     (words.drop 35).take 5 = ["דרודף", "הוא", "ואפילו", "אחר", "נמי"]) ∧
    (scope owner true ≠ scope owner false ↔ owner = false) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> decide

theorem consequence (localRule : Bool) :
    ((words.drop 40).take 9 = ["אלא", "ומת", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "למה", "לי"] ∧
     (words.drop 49).take 2 = ["מרוצח", "נפקא"] ∧
     (words.drop 55).take 5 = ["מות", "יומת", "המכה", "רוצח", "הוא"]) ∧
    (((context72bp9.drop 0).take 6 = ["שאני", "התם", "דאמר", "קרא", "מות", "יומת"]) ∧ (follows localRule true true ≠ follows localRule true false ↔ localRule = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases localRule <;> decide

end Talmud.TwoQuestionsInTheBurglarVerse
