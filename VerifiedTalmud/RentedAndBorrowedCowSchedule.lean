import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:8–10. Rented a hundred days, borrowed ninety, rented eighty, borrowed seventy, and the cow died while borrowed: the schedule marks borrowings as true, and for each borrowing the borrower owes a cow, so two cows by Rabbi Zeira. Mar bar Rav Ashi: only two, one for the borrowing and one for the rental, since all borrowings are one title and all rentals another. Rav Aha of Difti’s objection to Ravina in between is that it is one cow moving between rental and loan. -/
namespace Talmud.RentedAndBorrowedCowSchedule
open Catalog

def paragraph8 : List String := ["א\"ר", "זירא", "פעמים", "שהבעלים", "משלמין", "כמה", "פרות", "לשוכר", "היכי", "דמי", "אגרה", "מיניה", "מאה", "יומי", "והדר", "שיילה", "מיניה", "תשעין", "יומי", "הדר", "אגרה", "מיניה", "תמנן", "יומי", "והדר", "שיילה", "מיניה", "שבעין", "יומי", "ומתה", "בתוך", "ימי", "שאלתה", "דאכל", "שאלה", "ושאלה", "מיחייב", "חדא", "פרה"]
def paragraph9 : List String := ["א\"ל", "רב", "אחא", "מדיפתי", "לרבינא", "מכדי", "חדא", "פרה", "היא", "עיילה", "ואפקה", "אפקה", "משכירות", "ועיילה", "לשאילה", "אפקה", "משאילה", "ועיילה", "לשכירות", "א\"ל", "ומי", "איתא", "לפרה", "בעינא", "דנימא", "ליה", "הכי"]
def paragraph10 : List String := ["מר", "בר", "רב", "אשי", "אמר", "אין", "לו", "עליהן", "אלא", "שתי", "פרות", "חדא", "דשאלה", "וחדא", "דשכירות", "שום", "שאלה", "אחת", "היא", "ושום", "שכירות", "אחת", "היא", "דשאלה", "קני", "לגמרי", "דשכירות", "עבד", "בה", "ימי", "שכירותיה", "ומיהדר", "ליה", "למרה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev schedule : List Bool := [false, true, false, true]
abbrev zeiraCows : Nat := (schedule.filter id).length
abbrev marCows (borrowings rentals : Nat) : Nat := min borrowings 1 + min rentals 1
abbrev counted (p : Person) : Nat := if p = «rav-zera» then zeiraCows else if p = «mar-b-rav-ashi» then marCows 2 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 40).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 43).take 1 = ["לרבינא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 66).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 33).take 6 = ["דאכל", "שאלה", "ושאלה", "מיחייב", "חדא", "פרה"]) ∧
    (counted «rav-zera» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 71).take 6 = ["אין", "לו", "עליהן", "אלא", "שתי", "פרות"]) ∧
    (counted «mar-b-rav-ashi» = 2 ∧ marCows 5 5 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RentedAndBorrowedCowSchedule
