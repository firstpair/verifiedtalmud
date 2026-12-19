import VerifiedTalmud.Catalog
/-! 44a:7–20. The burial exception contrasts with the refusal to distinguish obligatory wine. Read the verse about former days as specific to impurity. The shaving case has a distinct rule even where thirty days would exhaust the current count. The additional actor is included for shaving alone. The growth rationale distinguishes shaving from wine despite the shaving exception. For a count above thirty, the three losses are strictly ordered, in a simplified count that abstracts from end-of-term rules. -/
namespace Talmud.ThreeDistinctMeasuresOfNaziriteSeverity
open Catalog

def paragraph7 : List String := ["גמ׳", "וטומאה", "לא", "תותר", "מכללה", "ק\"ו", "מיין", "ומה", "יין", "שאינו", "סותר", "לא", "הותר", "מכללו", "טומאה", "שסותרת", "אינו", "דין", "שלא", "תותר", "מכללה"]
def paragraph8 : List String := ["ת\"ל", "(ויקרא", "כא,", "יא)", "לאביו", "ולאמו", "לא", "יטמא", "לאביו", "ולאמו", "לא", "יטמא", "אבל", "מיטמא", "הוא", "למת", "מצוה"]
def paragraph9 : List String := ["ויין", "יותר", "מכללו", "ק\"ו", "מטומאה", "מה", "טומאה", "שהיא", "סותרת", "הותרה", "מכללה", "יין", "שאינו", "סותר", "אינו", "דין", "שיותר", "מכללו", "אמר", "קרא", "(במדבר", "ו,", "ג)", "מיין", "ושכר", "יזיר", "לאסור", "יין", "מצוה", "כיין", "רשות"]
def paragraph10 : List String := ["ויין", "יסתור", "את", "הכל", "ק\"ו", "מטומאה", "מה", "טומאה", "שהותרה", "מכללה", "סותרת", "את", "הכל", "יין", "שלא", "הותר", "מכללו", "לא", "כ\"ש", "שיסתור"]
def paragraph11 : List String := ["אמר", "קרא", "(במדבר", "ו,", "יב)", "והימים", "הראשונים", "יפלו", "כי", "טמא", "נזרו", "טומאה", "סותרת", "ואין", "היין", "סותר"]
def paragraph12 : List String := ["והתגלחת", "תסתור", "את", "הכל", "ק\"ו", "מטומאה", "ומה", "טומאה", "שלא", "עשו", "בה", "מטמא", "כמיטמא", "סותרת", "את", "הכל", "תגלחת", "שעשו", "בה", "מגלח", "כמתגלח", "אינו", "דין", "שתסתור", "את", "הכל"]
def paragraph13 : List String := ["אמר", "קרא", "והימים", "הראשונים", "יפלו", "כי", "טמא", "נזרו", "טומאה", "סותרת", "את", "הכל", "ואין", "תגלחת", "סותרת", "את", "הכל"]
def paragraph14 : List String := ["וטומאה", "נעשה", "בה", "מטמא", "כמיטמא", "ק\"ו", "מתגלחת", "ומה", "תגלחת", "שאינה", "סותרת", "אלא", "שלשים", "עשה", "בה", "מגלח", "כמתגלח", "טומאה", "שהיא", "סותרת", "את", "הכל", "אינו", "דין", "שנעשה", "בה", "מטמא", "כמיטמא"]
def paragraph15 : List String := ["אמר", "קרא", "(במדבר", "ו,", "ט)", "וטמא", "ראש", "נזרו", "למטמא", "ראש", "נזרו"]
def paragraph16 : List String := ["ותגלחת", "לא", "נעשה", "בה", "מגלח", "כמתגלח", "ק\"ו", "מטומאה", "ומה", "טומאה", "שהיא", "סותרת", "את", "הכל", "לא", "עשו", "בה", "מטמא", "כמיטמא", "תגלחת", "שאינה", "סותרת", "אלא", "שלשים", "יום", "לא", "כל", "שכן", "שלא", "נעשה", "מגלח", "כמתגלח"]
def paragraph17 : List String := ["אמר", "קרא", "(במדבר", "ו,", "ה)", "תער", "לא", "יעבור", "על", "ראשו", "קרי", "ביה", "לא", "יעבור", "הוא", "ולא", "יעבור", "לאחר"]
def paragraph18 : List String := ["ותגלחת", "לא", "תותר", "מכללה", "ק\"ו", "מיין", "ומה", "יין", "שאינו", "סותר", "לא", "הותר", "מכללו", "תגלחת", "שסותרת", "אינו", "דין", "שלא", "תותר", "מכללה", "אמר", "רחמנא", "ראשו", "ואמר", "רחמנא", "זקנו"]
def paragraph19 : List String := ["ותגלחת", "לא", "תסתור", "כלל", "קל", "וחומר", "מיין", "ומה", "יין", "שלא", "הותר", "מכללו", "אינו", "סותר", "תגלחת", "שהותרה", "מכללה", "אינו", "דין", "שלא", "תסתור", "בעינן", "גידול", "שער", "והא", "ליכא"]
def paragraph20 : List String := ["ויין", "יסתור", "שלשים", "יום", "ק\"ו", "מתגלחת", "ומה", "תגלחת", "שהותרה", "מכללה", "סותרת", "יין", "שלא", "הותר", "מכללו", "אינו", "דין", "שיסתור", "מידי", "הוא", "טעמא", "אלא", "משום", "גידול", "שער", "גבי", "יין", "הא", "קאים", "שערו:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
inductive Case where
  | wine | impurity | shave
  deriving DecidableEq
def exceptionRule (x : Case) := x != .wine
def allLost (x : Case) := x == .impurity
def otherActor (x : Case) := x == .shave
def remaining (x : Case) (credited : Nat) :=
  match x with
  | .wine => credited
  | .impurity => 0
  | .shave => credited - 30

theorem textualCase (x : Case) :
    ((words.drop 1).take 6 = ["וטומאה", "לא", "תותר", "מכללה", "ק\"ו", "מיין"] ∧
     (words.drop 33).take 5 = ["אבל", "מיטמא", "הוא", "למת", "מצוה"] ∧
     (words.drop 64).take 5 = ["לאסור", "יין", "מצוה", "כיין", "רשות"] ∧
     (words.drop 69).take 4 = ["ויין", "יסתור", "את", "הכל"] ∧
     (words.drop 100).take 5 = ["טומאה", "סותרת", "ואין", "היין", "סותר"] ∧
     (words.drop 105).take 4 = ["והתגלחת", "תסתור", "את", "הכל"] ∧
     (words.drop 139).take 9 = ["טומאה", "סותרת", "את", "הכל", "ואין", "תגלחת", "סותרת", "את", "הכל"]) ∧
    ((allLost x = true → exceptionRule x = true) ∧ (exceptionRule x = true ∧ allLost x = false ↔ x = .shave) ∧ (allLost x = false ∧ exceptionRule x = false ↔ x = .wine)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (n : Nat) :
    ((words.drop 148).take 5 = ["וטומאה", "נעשה", "בה", "מטמא", "כמיטמא"] ∧
     (words.drop 184).take 3 = ["למטמא", "ראש", "נזרו"] ∧
     (words.drop 187).take 6 = ["ותגלחת", "לא", "נעשה", "בה", "מגלח", "כמתגלח"] ∧
     (words.drop 231).take 6 = ["לא", "יעבור", "הוא", "ולא", "יעבור", "לאחר"] ∧
     (words.drop 237).take 4 = ["ותגלחת", "לא", "תותר", "מכללה"] ∧
     (words.drop 259).take 4 = ["ראשו", "ואמר", "רחמנא", "זקנו"] ∧
     (words.drop 263).take 4 = ["ותגלחת", "לא", "תסתור", "כלל"] ∧
     (words.drop 284).take 5 = ["בעינן", "גידול", "שער", "והא", "ליכא"] ∧
     (words.drop 289).take 4 = ["ויין", "יסתור", "שלשים", "יום"] ∧
     (words.drop 314).take 5 = ["גבי", "יין", "הא", "קאים", "שערו:"]) ∧
    (30 < n → otherActor .shave ≠ otherActor .impurity ∧ remaining .impurity n < remaining .shave n ∧ remaining .shave n < remaining .wine n) := by
  refine ⟨by decide, ?_⟩
  intro h
  refine ⟨by decide, ?_⟩
  simp only [remaining]
  omega

end Talmud.ThreeDistinctMeasuresOfNaziriteSeverity
