import VerifiedTalmud.Catalog
/-! 47b:4–9. The challenge to Rav Ḥanina of Sura retains the privacy concern at night. In the two closing solutions the strip serves children or is fenced with thorns so it does not enlarge the space available to the adjoining shrine. Rank the three cases after a movable object has been taken out. Zero means no remaining restriction here, one requires stripping the added finish, and two denotes a house built from the outset for worship. -/
namespace Talmud.TheVacantStripAndThreeHouses
open Catalog

def paragraph4 : List String := ["גמ׳", "והא", "קא", "מרווח", "לעבודת", "כוכבים", "א\"ר", "חנינא", "מסורא", "דעבד", "ליה", "בית", "הכסא"]
def paragraph5 : List String := ["והא", "בעי", "צניעותא", "דעבד", "ליה", "בית", "הכסא", "דלילה"]
def paragraph6 : List String := ["והא", "אמר", "מר", "איזהו", "צנוע", "הנפנה", "בלילה", "במקום", "שנפנה", "ביום", "ואע\"ג", "דאוקימנא", "בכדרך", "מיהו", "צניעותא", "בעי", "למעבד"]
def paragraph7 : List String := ["דעבד", "ליה", "לתינוקות"]
def paragraph8 : List String := ["א\"נ", "דגדיר", "ליה", "בהיזמי", "והינגי:"]
def paragraph9 : List String := ["מתני׳", "שלשה", "בתים", "הן", "בית", "שבנאו", "מתחלה", "לעבודת", "כוכבים", "הרי", "זה", "אסור", "סיידו", "וכיידו", "לעבודת", "כוכבים", "וחידש", "נוטל", "מה", "שחידש", "הכניס", "לתוכה", "עבודת", "כוכבים", "והוציאה", "הרי", "זה", "מותר:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context47bp4 : List String := ["גמ׳", "והא", "קא", "מרווח", "לעבודת", "כוכבים", "א\"ר", "חנינא", "מסורא", "דעבד", "ליה", "בית", "הכסא"]
inductive House where
  | built | decorated | temporary
  deriving DecidableEq
def screened (child thorn _night : Bool) := child || thorn
def removal : House → Nat
  | .built => 2
  | .decorated => 1
  | .temporary => 0
def inPassage (p : Person) : Bool :=
  if p = «rav-hanina-from-sura» then decide ((context47bp4.drop 7).take 2 = ["חנינא", "מסורא"]) else
  false

theorem textualCase (c h n : Bool) :
    (inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 1).take 5 = ["והא", "קא", "מרווח", "לעבודת", "כוכבים"] ∧
     (words.drop 18).take 3 = ["בית", "הכסא", "דלילה"] ∧
     (words.drop 34).take 4 = ["מיהו", "צניעותא", "בעי", "למעבד"] ∧
     (words.drop 38).take 3 = ["דעבד", "ליה", "לתינוקות"] ∧
     (words.drop 42).take 4 = ["דגדיר", "ליה", "בהיזמי", "והינגי:"]) ∧
    (screened c h true = screened c h false ∧ (screened c h n = false ↔ c = false ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases n <;> decide

theorem consequence (h : House) :
    ((words.drop 47).take 3 = ["שלשה", "בתים", "הן"] ∧
     (words.drop 63).take 3 = ["נוטל", "מה", "שחידש"] ∧
     (words.drop 70).take 4 = ["והוציאה", "הרי", "זה", "מותר:"]) ∧
    ((removal h = 0 ↔ h = .temporary) ∧ (removal h = 1 ↔ h = .decorated)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheVacantStripAndThreeHouses
