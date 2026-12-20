import VerifiedTalmud.Catalog
/-! 8a:11. Assume, as the objection does, one regular term for each item. With fewer gourds than mustard seeds the gourd count is complete at a date that does not exhaust the seed count. No particular basket size is assumed. In the question following Rabbi Yoḥanan’s reading of Rabbi Yehuda, distinguish entering a status from establishing its end. Under the provisional separate-terms model a completed low count leaves a precise interval of disagreement. The next response revisits that model. -/
namespace Talmud.ThePossibleContentsOfTheBasket
open Catalog

def words : List String := ["אמאי", "לא", "ליחזיה", "לקופה", "כאילו", "מלאה", "קישואין", "ודלועין", "ותיהוי", "ליה", "תקנתא", "הא", "ס\"ד", "נזירות", "הוא", "דקביל", "עילויה"]
def context8ap10 : List String := ["רבי", "יוחנן", "אמר", "אפילו", "תימא", "רבי", "יהודה", "התם", "לא", "נחית", "ליה", "לנזירות", "הכא", "נחית", "ליה", "לנזירות", "במאי", "לסלוקיה", "מיניה"]
def context8ap3 : List String := ["הריני", "נזיר", "מלא", "הבית", "או", "מלא", "הקופה", "בודקין", "אותו", "אם", "אמר", "אחת", "גדולה", "נזרתי", "נזיר", "ל'", "יום", "ואם", "אמר", "סתם", "נזרתי", "רואין", "את", "הקופה", "כאילו", "היא", "מלאה", "חרדל", "ונזיר", "כל", "ימיו"]
def context8bp1 : List String := ["דר'", "יהודה", "סבר", "לה", "כרבי", "דתנן", "רבי", "אומר", "אין", "זה", "מגלח", "אחת", "לשלשים", "יום", "ואיזהו", "שמגלח", "אחת", "לשלשים", "יום", "האומר", "[הרי]", "עלי", "נזירות", "כשער", "ראשי", "וכעפר", "הארץ", "וכחול", "הים"]


def completed (items days : Nat) := 30 * items ≤ days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context8ap10.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context8ap10.drop 3).take 4 = ["אפילו", "תימא", "רבי", "יהודה"]) else
  false

theorem largeItems (g s : Nat) :
    ((context8ap3.drop 21).take 7 = ["רואין", "את", "הקופה", "כאילו", "היא", "מלאה", "חרדל"] ∧
     (words.drop 4).take 7 = ["כאילו", "מלאה", "קישואין", "ודלועין", "ותיהוי", "ליה", "תקנתא"]) ∧
    (g < s → completed g (30*g) ∧ ¬completed s (30*g)) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

theorem initialAssumption (g s d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context8bp1.drop 1).take 4 = ["יהודה", "סבר", "לה", "כרבי"] ∧
     (words.drop 11).take 6 = ["הא", "ס\"ד", "נזירות", "הוא", "דקביל", "עילויה"]) ∧
    (completed g d ∧ ¬completed s d ↔ 30*g ≤ d ∧ d < 30*s) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

end Talmud.ThePossibleContentsOfTheBasket
