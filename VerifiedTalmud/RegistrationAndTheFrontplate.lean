import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SendingAnOfferingWhileImpure
/-! 23a:1–2, 23a:3, 23a:4–5, 23a:11. Use repetition to make registration indispensable. Compare the proposed analogy for capacity to eat with the Elders’ refusal to draw it. Use the prior distinction between an initial prescription and acceptance after the event. Even allowing acceptance, permission at the outset distinguishes the two kinds of owner impurity. In the comparison hold blood impurity fixed. Moving the bodily impediment from the owner to the priest can preserve the distinction while removing the inference about the owner. Use the answer across the page break. Within this proposal require impurity and a category with a communal exception. The scope of the exception remains to be discussed. -/
namespace Talmud.RegistrationAndTheFrontplate
open Catalog

def paragraph1 : List String := ["לפי", "אכלו", "למצוה"]
def paragraph2 : List String := ["ולעכובי", "לא", "והתניא", "(שמות", "יב,", "ד)", "במכסת", "נפשות", "מלמד", "שאין", "הפסח", "נשחט", "אלא", "למנוייו", "שחטו", "שלא", "למנוייו", "יכול", "יהא", "כעובר", "על", "המצוה", "תלמוד", "לומר", "תכוסו", "הכתוב", "שנה", "עליו", "לעכב", "ואיתקש", "אוכלין", "למנויין"]
def paragraph3 : List String := ["זקני", "דרום", "לא", "מקשי", "וכי", "לא", "מקשי", "נמי", "מהא", "נמי", "אית", "להו", "פירכא", "ומה", "במקום", "שנטמאו", "בעלים", "בשרץ", "שמשלחין", "קרבנותיהם", "לכתחילה", "כהן", "שנטמא", "בשרץ", "אינו", "מרצה", "מקום", "שנטמאו", "בעלים", "במת", "שאין", "משלחין", "קרבנותיהן", "לכתחילה", "כהן", "שנטמא", "במת", "אינו", "דין", "שאינו", "מרצה"]
def paragraph4 : List String := ["מיתיבי", "מפני", "שאמרו", "נזיר", "ועושה", "פסח", "הציץ", "מרצה", "על", "טומאת", "דם", "ואין", "הציץ", "מרצה", "על", "טומאת", "הגוף"]
def paragraph5 : List String := ["במאי", "אילימא", "בטומאת", "שרץ", "האמרת", "שוחטין", "וזורקין", "על", "טומאת", "שרץ", "אלא", "טומאת", "מת", "וקתני", "אין", "הציץ", "מרצה", "אלמא", "נטמאו", "בעלים", "במת", "אין", "משלחין", "קרבנותיהם"]
def paragraph11 : List String := ["תא", "שמע", "(שמות", "כח,", "לח)", "ונשא", "אהרן", "את", "עון", "הקדשי'", "וכי", "איזהו", "עון", "נושא"]
def context22bp16 : List String := ["והא", "כתיב", "(שמות", "יב,", "ד)", "איש"]
def context23ap6 : List String := ["לא", "אי", "דאיטמו", "בעלים", "במת", "ה\"נ", "הכא", "במאי", "עסקינן", "כגון", "שנטמא", "כהן", "בשרץ"]
def context23bp2 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בצבור"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph11

def eligible (listed eats linked : Bool) := listed && (!linked || eats)
def borne (blood body : Bool) := blood && !body

def inPassage (p : Person) : Bool :=
  if p = «elders-of-the-south» then decide ((words.drop 35).take 2 = ["זקני", "דרום"]) else
  if p = «aaron» then decide ((words.drop 123).take 1 = ["אהרן"]) else
  false

theorem theProposedLink (l e : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (context22bp16.drop 0).take 2 = ["והא", "כתיב"] ∧
     (words.drop 0).take 3 = ["לפי", "אכלו", "למצוה"] ∧
     (words.drop 28).take 7 = ["הכתוב", "שנה", "עליו", "לעכב", "ואיתקש", "אוכלין", "למנויין"]) ∧
    (eligible l e true ≠ eligible l e false ↔ l = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem newObjection (initial : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (words.drop 53).take 3 = ["שמשלחין", "קרבנותיהם", "לכתחילה"] ∧
     (words.drop 65).take 4 = ["שאין", "משלחין", "קרבנותיהן", "לכתחילה"]) ∧
    (SendingAnOfferingWhileImpure.accepted true false initial ≠ initial ↔ initial = false) := by
  refine ⟨by decide, ?_⟩
  cases initial <;> decide

theorem twoBearers (owner priest : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (context23ap6.drop 9).take 4 = ["כגון", "שנטמא", "כהן", "בשרץ"] ∧
     (words.drop 82).take 5 = ["הציץ", "מרצה", "על", "טומאת", "דם"] ∧
     (words.drop 103).take 7 = ["אלא", "טומאת", "מת", "וקתני", "אין", "הציץ", "מרצה"]) ∧
    (borne true owner ≠ borne true priest ↔ owner ≠ priest) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> cases priest <;> decide

theorem whichFault (impurity exceptionExists : Bool) :
    (inPassage «aaron» = true ∧
     (context23bp2.drop 4).take 5 = ["עון", "טומאה", "שהותרה", "מכללה", "בצבור"] ∧
     (words.drop 122).take 4 = ["ונשא", "אהרן", "את", "עון"] ∧
     (words.drop 127).take 4 = ["וכי", "איזהו", "עון", "נושא"]) ∧
    ((impurity && exceptionExists) ≠ impurity ↔ impurity = true ∧ exceptionExists = false) := by
  refine ⟨by decide, ?_⟩
  cases impurity <;> cases exceptionExists <;> decide

end Talmud.RegistrationAndTheFrontplate
