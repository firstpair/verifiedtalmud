import VerifiedTalmud.Catalog
/-! 19a:2–3. The flags mark that the husband admits giving it and that it is returned to the wife. Without his admission it goes to neither. Months are numbered from Nisan, so Nisan is 1 and Tishrei 7. If written earlier than given, the bill could be used to seize produce sold in between. -/
namespace Talmud.BillWrittenInNisanGivenInTishrei
open Catalog

def paragraph2 : List String := ["גופא", "מצא", "גט", "אשה", "בשוק", "בזמן", "שהבעל", "מודה", "יחזיר", "לאשה", "אין", "הבעל", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]
def paragraph3 : List String := ["בזמן", "שהבעל", "מודה", "מיהא", "יחזיר", "לאשה", "וליחוש", "שמא", "כתב", "ליתן", "בניסן", "ולא", "נתן", "לה", "עד", "תשרי", "(מתני'", "בבא", "בתרא", "קסז", "א)", "ואזל", "בעל", "זבין", "פירי", "מניסן", "ועד", "תשרי", "ומפקא", "לגיטא", "דכתב", "בניסן", "ואתיא", "למטרף", "לקוחות", "שלא", "כדין"]

def words : List String := paragraph2 ++ paragraph3
abbrev returnBill (admits toWife : Bool) : Bool := admits && toWife
abbrev wrongfulSeizure (writtenMonth givenMonth : Nat) : Bool := decide (writtenMonth < givenMonth)

theorem textualCase (w : Bool) :
    ((words.drop 5).take 5 = ["בזמן", "שהבעל", "מודה", "יחזיר", "לאשה"]) ∧
    (returnBill true true = true ∧ returnBill false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 26).take 9 = ["שמא", "כתב", "ליתן", "בניסן", "ולא", "נתן", "לה", "עד", "תשרי"]) ∧
    (wrongfulSeizure 1 7 = true ∧ wrongfulSeizure 7 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BillWrittenInNisanGivenInTishrei
