import VerifiedTalmud.Catalog
/-! 25b:8–9, 25b:10–12, 25b:13, 25b:14–15. Rav Sheshet cites the baraita in a discussion of liability for eating while impure. With earlier permission fixed, present loss of edibility distinguishes the two readings. Treat both descriptions of the leftover as one class. An inclusion and a limitation can now distinguish it from piggul, without assigning different outcomes to synonymous descriptions. Assume the consumption and impurity conditions. A separate acceptance route is the only feature in this comparison that can mask a difference of prior fitness. Under the distinction Rav Sheshet draws in connection with Rabbi Eliezer, the frontplate supplies acceptance for impurity. It does not cure departure from the courtyard. Hold subsequent sprinkling fixed. -/
namespace Talmud.APreviousTimeOfFitness
open Catalog

def paragraph8 : List String := ["ושאינו", "ניתר", "לטהורין", "אין", "חייבין", "עליו", "משום", "טומאה"]
def paragraph9 : List String := ["או", "אינו", "אלא", "נאכל", "לטהורין", "חייבין", "עליו", "משום", "טומאה", "ושאינו", "נאכל", "לטהורין", "אין", "חייבין", "עליו", "משום", "טומאה", "אוציא", "אני", "את", "הלן", "ואת", "היוצא", "שאינן", "נאכלין", "לטהורים"]
def paragraph10 : List String := ["ת\"ל", "אשר", "ליי'", "ריבה"]
def paragraph11 : List String := ["יכול", "שאני", "מרבה", "את", "הפיגולין", "ואת", "הנותרות"]
def paragraph12 : List String := ["נותרות", "היינו", "לן", "אלא", "אף", "הפיגולין", "כנותרות", "ת\"ל", "מזבח", "השלמים", "מיעט"]
def paragraph13 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "אחר", "שריבה", "הכתוב", "ומיעט", "אמרת", "מרבה", "אני", "את", "אלו", "שהיתה", "להן", "שעת", "הכושר", "ומוציא", "אני", "את", "אלו", "שלא", "היתה", "להן", "שעת", "הכושר"]
def paragraph14 : List String := ["וא\"ת", "בשר", "שנטמא", "לפני", "זריקת", "דמים", "ואכלו", "לאחר", "זריקת", "דמים", "מפני", "מה", "חייבין", "עליו", "משום", "טומאה", "מפני", "שהציץ", "מרצה"]
def paragraph15 : List String := ["נטמא", "אין", "יוצא", "לא"]
def context25bp6 : List String := ["מתקיף", "לה", "רב", "ששת", "ומי", "מצית", "אפכת", "לה", "והתניא", "יכול", "בשר", "שנטמא", "לפני", "זריקת", "דמים", "יהו", "חייבין", "עליהן", "משום", "טומאה"]
def context25bp16 : List String := ["מאן", "שמעת", "ליה", "דאמר", "אין", "זריקה", "מועלת", "ליוצא", "רבי", "אליעזר", "וקתני", "דמרצה", "ציץ", "על", "אכילות"]
def context25bp7 : List String := ["ת\"ל", "(ויקרא", "ז,", "יט)", "כל", "טהור", "יאכל", "בשר", "והנפש", "אשר", "תאכל", "בשר", "מזבח", "השלמים", "אשר", "ליי'", "וטומאתו", "עליו", "ונכרתה", "הניתר", "לטהורין", "חייבין", "עליו", "משום", "טומאה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def included (everFit accepted : Bool) := everFit || accepted
def plate (impure removed : Bool) := impure && !removed

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context25bp6.drop 0).take 4 = ["מתקיף", "לה", "רב", "ששת"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context25bp16.drop 8).take 2 = ["רבי", "אליעזר"]) else
  false

theorem timing (edible : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context25bp7.drop 19).take 6 = ["הניתר", "לטהורין", "חייבין", "עליו", "משום", "טומאה"] ∧
     (words.drop 0).take 8 = ["ושאינו", "ניתר", "לטהורין", "אין", "חייבין", "עליו", "משום", "טומאה"] ∧
     (words.drop 25).take 9 = ["אוציא", "אני", "את", "הלן", "ואת", "היוצא", "שאינן", "נאכלין", "לטהורים"]) ∧
    (included true false ≠ edible ↔ edible = false) := by
  refine ⟨by decide, ?_⟩
  cases edible <;> decide

theorem sameClass (p : Bool) :
    ((words.drop 34).take 4 = ["ת\"ל", "אשר", "ליי'", "ריבה"] ∧
     (words.drop 38).take 7 = ["יכול", "שאני", "מרבה", "את", "הפיגולין", "ואת", "הנותרות"] ∧
     (words.drop 45).take 7 = ["נותרות", "היינו", "לן", "אלא", "אף", "הפיגולין", "כנותרות"]) ∧
    ((included true false, included true false) ≠ (included true false, included p false) ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem criterion (a : Bool) :
    ((words.drop 73).take 4 = ["שהיתה", "להן", "שעת", "הכושר"] ∧
     (words.drop 77).take 9 = ["ומוציא", "אני", "את", "אלו", "שלא", "היתה", "להן", "שעת", "הכושר"]) ∧
    (included true a ≠ included false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem plateException (f i o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context25bp16.drop 10).take 5 = ["וקתני", "דמרצה", "ציץ", "על", "אכילות"] ∧
     (words.drop 87).take 9 = ["בשר", "שנטמא", "לפני", "זריקת", "דמים", "ואכלו", "לאחר", "זריקת", "דמים"] ∧
     (words.drop 105).take 4 = ["נטמא", "אין", "יוצא", "לא"]) ∧
    (included f (plate i o) ≠ f ↔ f = false ∧ i = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> cases o <;> decide

end Talmud.APreviousTimeOfFitness
