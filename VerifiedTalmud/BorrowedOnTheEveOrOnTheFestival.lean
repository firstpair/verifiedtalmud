import VerifiedTalmud.Catalog
/-! 38a:7–8. The flags mark borrowing on the eve, delivery before the Festival began, and a habit of borrowing from this lender. Rabbi Yoḥanan rules that a vessel borrowed on the eve is as the feet of the borrower even if it was handed over only on the Festival. A vessel borrowed on the Festival stays as the feet of the lender, even when the borrower habitually borrows from him, since the lender may expect someone else to borrow it. -/
namespace Talmud.BorrowedOnTheEveOrOnTheFestival
open Catalog

def paragraph7 : List String := ["מסייע", "ליה", "לר'", "יוחנן", "דא\"ר", "יוחנן", "השואל", "כלי", "מחבירו", "מערב", "יום", "טוב", "אף", "על", "פי", "שלא", "נתנו", "לו", "אלא", "ביו\"ט", "הרי", "הוא", "כרגלי", "השואל:"]
def paragraph8 : List String := ["ביו\"ט", "כרגלי", "המשאיל:", "פשיטא", "לא", "צריכא", "דרגיל", "ושאיל", "מיניה", "מהו", "דתימא", "ברשותיה", "קא", "מוקים", "ליה", "קמ\"ל", "מימר", "אמר", "דלמא", "משכח", "איניש", "אחרינא", "ואזיל", "ושאיל", "מיניה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev borrowerFeet (borrowedOnEve deliveredBefore habitual : Bool) : Bool := borrowedOnEve

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 12 = ["השואל", "כלי", "מחבירו", "מערב", "יום", "טוב", "אף", "על", "פי", "שלא", "נתנו", "לו"]) ∧
    (borrowerFeet true false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 5 = ["לא", "צריכא", "דרגיל", "ושאיל", "מיניה"]) ∧
    (borrowerFeet false d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BorrowedOnTheEveOrOnTheFestival
