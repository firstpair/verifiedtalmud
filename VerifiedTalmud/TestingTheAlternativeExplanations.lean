import VerifiedTalmud.Catalog
import VerifiedTalmud.ReallocatingAClauseAndTwoGrounds
/-! 55a:4, 55a:19. Focus on the two parallel clauses. Fix the ordinary case for each and vary whether the other mode counts. The repeated formula covers both equally, unlike either one-sided classification in the exchange. The continuation contrasts incident without disgrace with disgrace without the corresponding incident. The common case with both cannot decide. Find when the two single-ground explanations disagree while at least one reason applies. -/
namespace Talmud.TestingTheAlternativeExplanations
open Catalog

def paragraph4 : List String := ["תניא", "(דלא", "כתרוייהו)", "זכר", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "הבהמה", "בין", "כדרכה", "בין", "שלא", "כדרכה", "והאשה", "המביאה", "את", "הבהמה", "עליה", "בין", "כדרכה", "בין", "שלא", "כדרכה", "חייב"]
def paragraph19 : List String := ["ת\"ש", "ד\"א", "שלא", "תהא", "בהמה", "עוברת", "בשוק", "ויאמרו", "זו", "היא", "שנסקל", "פלוני", "על", "ידה", "מאי", "לאו"]
def context55ap2 : List String := ["דרש", "רב", "נחמן", "בר", "רב", "חסדא", "באשה", "שני", "משכבות", "ובבהמה", "משכב", "אחד"]
def context55ap3 : List String := ["מתקיף", "לה", "רב", "פפא", "אדרבה", "אשה", "דאורחה", "היא", "אמשכב", "מיחייב", "אמידעם", "אחרינא", "לא", "מחייב", "בהמה", "דלאו", "אורחא", "היא", "לחייב", "עלה", "על", "כל", "נקב", "ונקב"]
def context55bp1 : List String := ["מדסיפא", "תקלה", "וקלון", "רישא", "תקלה", "בלא", "קלון", "והיכי", "דמי", "עובד", "כוכבים", "הבא", "על", "הבהמה"]
def context55bp2 : List String := ["לא", "סיפא", "תקלה", "וקלון", "רישא", "הא", "קמ\"ל", "דאפילו", "קלון", "בלא", "תקלה", "נמי", "מיחייבי", "והיכי", "דמי", "ישראל", "הבא", "על", "הבהמה", "בשוגג", "וכדבעי", "רב", "המנונא"]
def words : List String := paragraph4 ++ paragraph19

open ReallocatingAClauseAndTwoGrounds
def bothModes (ordinary second : Bool) := ordinary && second

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((context55ap2.drop 1).take 5 = ["רב", "נחמן", "בר", "רב", "חסדא"]) else
  if p = «rav-pappa» then decide ((context55ap3.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  false

theorem symmetry (a b : Bool) :
    (inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["תניא", "(דלא", "כתרוייהו)"] ∧
     (words.drop 12).take 5 = ["בין", "כדרכה", "בין", "שלא", "כדרכה"] ∧
     (words.drop 22).take 5 = ["בין", "כדרכה", "בין", "שלא", "כדרכה"]) ∧
    ((bothModes true a && bothModes true b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem missingGround (i d : Bool) :
    ((context55bp1.drop 0).take 7 = ["מדסיפא", "תקלה", "וקלון", "רישא", "תקלה", "בלא", "קלון"] ∧
     (context55bp2.drop 7).take 6 = ["דאפילו", "קלון", "בלא", "תקלה", "נמי", "מיחייבי"] ∧
     (words.drop 30).take 12 = ["שלא", "תהא", "בהמה", "עוברת", "בשוק", "ויאמרו", "זו", "היא", "שנסקל", "פלוני", "על", "ידה"]) ∧
    ((eitherGround i d = true ∧ i ≠ d) ↔ (i = true ∧ d = false) ∨ (i = false ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

end Talmud.TestingTheAlternativeExplanations
