import VerifiedTalmud.Catalog
/-! 59a:5, 59a:16–17, 59a:18. In the answer Rabbi Meir’s praise is confined to study of the seven applicable commands. Find precisely where extending it to every topic would add a case to the discussion with Rabbi Yoḥanan. Treat the two replies as denying a matched premise in the comparison, respectively the setting of conquest and a presumption of waiver. This models the argument without generalizing its assumptions beyond the examples. For Rabbi Yosei son of Rabbi Ḥanina’s rule, compare a command addressed earlier and repeated at Sinai with a repetition test that fails to check the earlier audience. -/
namespace Talmud.WhichSevenAndWhichRepetitions
open Catalog

def paragraph5 : List String := ["התם", "בשבע", "מצות", "דידהו:"]
def paragraph16 : List String := ["ולא", "והרי", "יפת", "תואר", "התם", "משום", "דלאו", "בני", "כיבוש", "נינהו"]
def paragraph17 : List String := ["והרי", "פחות", "משוה", "פרוטה", "התם", "משום", "דלאו", "בני", "מחילה", "נינהו:"]
def paragraph18 : List String := ["כל", "מצוה", "שנאמרה", "לבני", "נח", "ונישנית", "בסיני", "לזה", "ולזה", "נאמרה"]
def context59ap4 : List String := ["מיתיבי", "היה", "ר\"מ", "אומר", "מניין", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "שהוא", "ככהן", "גדול", "שנאמר", "(ויקרא", "יח,", "ה)", "אשר", "יעשה", "אותם", "האדם", "וחי", "בהם", "כהנים", "לוים", "וישראלים", "לא", "נאמר", "אלא", "האדם", "הא", "למדת", "שאפילו", "עובד", "כוכבים", "ועוסק", "בתורה", "הרי", "הוא", "ככהן", "גדול"]
def context59ap2 : List String := ["ואמר", "ר'", "יוחנן", "עובד", "כוכבים", "שעוסק", "בתורה", "חייב", "מיתה", "שנאמר", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "לנו", "מורשה", "ולא", "להם"]
def context59ap11 : List String := ["כדר'", "יוסי", "בר'", "חנינא", "דא\"ר", "יוסי", "בר'", "חנינא", "כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"]
def context59ap15 : List String := ["לבני", "נח", "ולא", "נשנית", "בסיני", "לישראל", "נאמרה", "ולא", "לבני", "נח:", "אדרבה", "מדלא", "נישנית", "בסיני", "לבני", "נח", "נאמרה", "ולא", "לישראל", "ליכא", "מידעם", "דלישראל", "שרי", "ולעובד", "כוכבים", "אסור"]
def words : List String := paragraph5 ++ paragraph16 ++ paragraph17 ++ paragraph18

def praisedHere (studies ownSeven : Bool) := studies && ownSeven
def counterexample (unequal sameScope : Bool) := unequal && sameScope
def both (early repeated : Bool) := early && repeated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context59ap4.drop 2).take 2 = ["ר\"מ", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context59ap2.drop 0).take 3 = ["ואמר", "ר'", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context59ap11.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem topic (s o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["התם", "בשבע", "מצות", "דידהו:"]) ∧
    (praisedHere s o ≠ s ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem differentPremises (u s : Bool) :
    ((context59ap15.drop 19).take 7 = ["ליכא", "מידעם", "דלישראל", "שרי", "ולעובד", "כוכבים", "אסור"] ∧
     (words.drop 8).take 6 = ["התם", "משום", "דלאו", "בני", "כיבוש", "נינהו"] ∧
     (words.drop 18).take 6 = ["התם", "משום", "דלאו", "בני", "מחילה", "נינהו:"]) ∧
    (counterexample u s ≠ u ↔ u = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

theorem statedTwice (e r : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 24).take 10 = ["כל", "מצוה", "שנאמרה", "לבני", "נח", "ונישנית", "בסיני", "לזה", "ולזה", "נאמרה"]) ∧
    (both e r ≠ r ↔ e = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

end Talmud.WhichSevenAndWhichRepetitions
