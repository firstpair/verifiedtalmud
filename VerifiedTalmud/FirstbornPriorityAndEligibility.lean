import VerifiedTalmud.Catalog
/-! 24a:10–15. Rav Aḥa’s suggestion is answered through paternal inheritance. The model tests paternal brotherhood and overlapping lives with other conditions fixed. The first field records eligibility and the second the firstborn preference. A younger brother alive during the deceased’s lifetime supplies a counterexample to exclusivity. -/
namespace Talmud.FirstbornPriorityAndEligibility
open Catalog

def paragraph10 : List String := ["ודלמא", "הכי", "קאמר", "להו", "רחמנא", "לבית", "דין", "אמרו", "ליה", "ליבם", "יקום", "על", "שם", "אחיו", "אלא", "אתאי", "גזרה", "שוה", "אפיקתיה", "לגמרי"]
def paragraph11 : List String := ["השתא", "דאמרת", "קרא", "בגדול", "כתיב", "אימא", "בכור", "לייבם", "פשוט", "לא", "לייבם"]
def paragraph12 : List String := ["א\"כ", "אשת", "אחיו", "שלא", "היה", "בעולמו", "דמיעט", "רחמנא", "למה", "לי"]
def paragraph13 : List String := ["פריך", "רב", "אחא", "ואימא", "למעוטי", "בוכרא", "דאמא", "ההוא", "לא", "מצית", "אמרת", "דיבום", "בנחלה", "תלה", "רחמנא", "ונחלה", "מן", "האב", "ולא", "מן", "האם"]
def paragraph14 : List String := ["ואימא", "כי", "איכא", "בכור", "תתקיים", "מצות", "יבום", "כי", "ליכא", "בכור", "לא", "תתקיים", "מצות", "יבום", "אמר", "קרא", "ומת", "אחד", "מהם", "מי", "לא", "עסקינן", "דמית", "בכור", "ואמר", "רחמנא", "לייבם", "קטן"]
def paragraph15 : List String := ["ואימא", "דמית", "קטן", "ואמר", "רחמנא", "לייבם", "בכור", "הא", "מיעט", "רחמנא", "אשת", "אחיו", "שלא", "היה", "בעולמו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev eligible291 (paternal coexisted oldest : Bool) := (paternal && coexisted, paternal && coexisted && oldest)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 42).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 41).take 7 = ["פריך", "רב", "אחא", "ואימא", "למעוטי", "בוכרא", "דאמא"] ∧
     (words.drop 52).take 10 = ["דיבום", "בנחלה", "תלה", "רחמנא", "ונחלה", "מן", "האב", "ולא", "מן", "האם"]) ∧
    ((eligible291 false c true).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 81).take 9 = ["מי", "לא", "עסקינן", "דמית", "בכור", "ואמר", "רחמנא", "לייבם", "קטן"] ∧
     (words.drop 97).take 8 = ["הא", "מיעט", "רחמנא", "אשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧
    (eligible291 true true false = (true,false) ∧ eligible291 true false false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornPriorityAndEligibility
