import VerifiedTalmud.Catalog
import VerifiedTalmud.FiveFormsOfExcavation
/-! 91a:3, 91a:10. Rava can retain Rabbi Akiva’s position by supposing evidence was accepted in the owner’s presence before he fled. Record only whether absence creates the particular evidentiary problem raised. Refine the injury rule of 50b by an assumed minimum for the particular injury. A pit just below ten can meet that minimum while a shallower one fails it. Neither reaches the presumption for death. -/
namespace Talmud.FlightAndAssessmentOfInjury
open Catalog

def paragraph3 : List String := ["אי", "ברח", "כי", "לא", "דנוהו", "דיני", "נפשות", "היכי", "דיינינא", "ליה", "דיני", "ממונות", "בלא", "בעלים", "דקביל", "סהדי", "וברח"]
def paragraph10 : List String := ["לא", "ממעלה", "למטה", "קא", "חשיב", "והכי", "קאמר", "עשרה", "מיתה", "איכא", "פחות", "מעשרה", "פורתא", "נזקין", "איתא", "מיתה", "ליכא", "ולעולם", "אימא", "לך", "יש", "אומד", "לנזקין", "וכל", "מידי", "ומידי", "כי", "היכי", "דמיתזקה", "ביה", "בעינן"]
def context91ap2 : List String := ["ואמינא", "להו", "אנא", "אפילו", "תימא", "רבי", "עקיבא", "הכא", "במאי", "עסקינן", "כגון", "שברח"]
def context90bp24 : List String := ["אמר", "רבא", "אשכחתינהו", "לרבנן", "דבי", "רב", "דיתבי", "וקאמרי", "הא", "מני", "ר\"ש", "התימני", "היא", "דאמר", "מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים"]
def context91ap8 : List String := ["ת\"ש", "מה", "בור", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "אף", "כל", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "הוזק", "בו", "חייב"]
def context91ap9 : List String := ["מאי", "לאו", "ממטה", "למעלה", "קא", "חשיב", "והכי", "קאמר", "מטפח", "ועד", "עשרה", "מיתה", "ליכא", "נזקין", "איכא", "אלמא", "לנזקין", "כל", "דהו", "שמע", "מינה", "אין", "אומדין", "לנזקין"]
def words : List String := paragraph3 ++ paragraph10

def canHear (fled heard : Bool) := !fled || heard
def suitable (depth need : Nat) := FiveFormsOfExcavation.liable .pit depth false ∧ need ≤ depth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context91ap2.drop 5).take 2 = ["רבי", "עקיבא"]) else
  if p = «rava» then decide ((context90bp24.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem sequence (heard : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (context91ap2.drop 10).take 2 = ["כגון", "שברח"] ∧
     (words.drop 7).take 10 = ["היכי", "דיינינא", "ליה", "דיני", "ממונות", "בלא", "בעלים", "דקביל", "סהדי", "וברח"]) ∧
    ((canHear true heard = true ↔ heard = true) ∧ canHear false heard = true) := by
  refine ⟨by decide, ?_⟩
  cases heard <;> decide

theorem descent (shallow need : Nat) :
    ((context91ap8.drop 17).take 4 = ["היו", "פחותין", "מעשרה", "טפחים"] ∧
     (context91ap9.drop 15).take 4 = ["אלמא", "לנזקין", "כל", "דהו"] ∧
     (words.drop 18).take 4 = ["ממעלה", "למטה", "קא", "חשיב"] ∧
     (words.drop 27).take 7 = ["פחות", "מעשרה", "פורתא", "נזקין", "איתא", "מיתה", "ליכא"] ∧
     (words.drop 37).take 3 = ["יש", "אומד", "לנזקין"]) ∧
    (shallow < need → need ≤ 9 → suitable 9 need ∧ ¬ suitable shallow need ∧ ¬ FiveFormsOfExcavation.liable .pit 9 true) := by
  refine ⟨by decide, ?_⟩
  simp [suitable, FiveFormsOfExcavation.liable] <;> omega

end Talmud.FlightAndAssessmentOfInjury
