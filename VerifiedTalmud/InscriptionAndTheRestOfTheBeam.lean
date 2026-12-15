import VerifiedTalmud.Catalog
/-! 6a:6–9. Compare confirmed synagogue intent with the unresolved possibility of consecration. In the inscribed case distinguish removing the writing from storing the entire beam. -/
namespace Talmud.InscriptionAndTheRestOfTheBeam
open Catalog

def paragraph6 : List String := ["מיתיבי", "עובד", "כוכבים", "שהתנדב", "קורה", "ושם", "כתוב", "עליה", "בודקין", "אותו", "אם", "אמר", "בדעת", "ישראל", "הפרשתיה", "יגוד", "וישתמש", "במותר", "ואם", "לאו", "טעונה", "גניזה", "חיישינן", "שמא", "בלבו", "לשמים"]
def paragraph7 : List String := ["טעמא", "דשם", "כתוב", "עליה", "דבעיא", "גניזה", "הא", "אין", "שם", "כתוב", "עליה", "לא", "בעיא", "גניזה"]
def paragraph8 : List String := ["הוא", "הדין", "דאע\"ג", "דאין", "שם", "כתוב", "עליה", "נמי", "בעיא", "גניזה", "והא", "קמ\"ל", "דאע\"ג", "דשם", "כתוב", "עליה", "יגוד", "וישתמש", "במותר", "דשם", "שלא", "במקומו", "לאו", "קדוש"]
def paragraph9 : List String := ["דתנן", "היה", "כתוב", "על", "ידות", "הכלים", "ועל", "כרעי", "המטה", "הרי", "זה", "יגוד", "ויגנוז"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev wholeInterment (synagogue _inscribed : Bool) := !synagogue
abbrev cutForStorage (synagogue inscribed : Bool) := synagogue && inscribed

theorem textualCase (s : Bool) :
    ((words.drop 32).take 8 = ["הא", "אין", "שם", "כתוב", "עליה", "לא", "בעיא", "גניזה"] ∧
     (words.drop 40).take 10 = ["הוא", "הדין", "דאע\"ג", "דאין", "שם", "כתוב", "עליה", "נמי", "בעיא", "גניזה"]) ∧
    (wholeInterment s false = wholeInterment s true ∧ (wholeInterment s false = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 56).take 8 = ["יגוד", "וישתמש", "במותר", "דשם", "שלא", "במקומו", "לאו", "קדוש"] ∧
     (words.drop 73).take 4 = ["הרי", "זה", "יגוד", "ויגנוז"]) ∧
    (cutForStorage s true = !wholeInterment s true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InscriptionAndTheRestOfTheBeam
