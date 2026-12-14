import VerifiedTalmud.Catalog
/-! 26b:4–6. The first flag says the young woman owns white garments, the second that the aim is not to shame those who have none. With that aim, every one of them borrows. The first flag selects the day of his wedding, the second the giving of the Torah. The wedding day is the giving of the Torah; the day of his gladness is the building of the Temple. -/
namespace Talmud.WhiteGarmentsAndTheWeddingDay
open Catalog

def paragraph4 : List String := ["אמר", "רבן", "שמעון", "בן", "גמליאל", "לא", "היו", "ימים", "טובים", "לישראל", "כחמשה", "עשר", "באב", "וכיוה\"כ", "שבהן", "בנות", "ירושלים", "יוצאות", "בכלי", "לבן", "שאולין", "שלא", "לבייש", "את", "מי", "שאין", "לו", "כל", "הכלים", "טעונין", "טבילה"]
def paragraph5 : List String := ["ובנות", "ירושלים", "יוצאות", "וחולות", "בכרמים", "ומה", "היו", "אומרות", "בחור", "שא", "נא", "עיניך", "וראה", "מה", "אתה", "בורר", "לך", "אל", "תתן", "עיניך", "בנוי", "תן", "עיניך", "במשפחה", "(משלי", "לא,", "ל)", "שקר", "החן", "והבל", "היופי", "אשה", "יראת", "ה'", "היא", "תתהלל", "ואומר", "(משלי", "לא,", "לא)", "תנו", "לה", "מפרי", "ידיה", "ויהללוה", "בשערים", "מעשיה"]
def paragraph6 : List String := ["וכן", "הוא", "אומר", "(שיר", "השירים", "ג,", "יא)", "צאינה", "וראינה", "בנות", "ציון", "במלך", "שלמה", "בעטרה", "שעטרה", "לו", "אמו", "ביום", "חתונתו", "וביום", "שמחת", "לבו", "ביום", "חתונתו", "זה", "מתן", "תורה", "וביום", "שמחת", "לבו", "זה", "בנין", "בית", "המקדש", "שיבנה", "במהרה", "בימינו:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustBorrow (hasOwn avoidShame : Bool) := avoidShame || !hasOwn
abbrev refersTo (weddingDay torah : Bool) := weddingDay == torah

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 5 = ["אמר", "רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «king-solomon» then decide ((words.drop 89).take 2 = ["במלך", "שלמה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 18).take 5 = ["בכלי", "לבן", "שאולין", "שלא", "לבייש"]) ∧
    (mustBorrow h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 100).take 5 = ["ביום", "חתונתו", "זה", "מתן", "תורה"]) ∧
    (refersTo w t = true ↔ (w = true ∧ t = true) ∨ (w = false ∧ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.WhiteGarmentsAndTheWeddingDay
