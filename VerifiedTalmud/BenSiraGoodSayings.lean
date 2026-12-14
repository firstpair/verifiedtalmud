import VerifiedTalmud.Catalog
/-! 100b:9–11. Let d be the original count and e its double. The first flag marks night, the second acceptance of his addition. Days are bad in either case. -/
namespace Talmud.BenSiraGoodSayings
open Catalog

def paragraph9 : List String := ["אמר", "רב", "יוסף", "מילי", "מעלייתא", "דאית", "ביה", "דרשינן", "להו", "אשה", "טובה", "מתנה", "טובה", "בחיק", "ירא", "אלהים", "תנתן", "אשה", "רעה", "צרעת", "לבעלה", "מאי", "תקנתיה", "יגרשנה", "מביתו", "ויתרפא", "מצרעתו", "אשה", "יפה", "אשרי", "בעלה", "מספר", "ימיו", "כפלים"]
def paragraph10 : List String := ["העלם", "עיניך", "מאשת", "חן", "פן", "תלכד", "במצודתה", "אל", "תט", "אצל", "בעלה", "למסוך", "עמו", "יין", "ושכר", "כי", "בתואר", "אשה", "יפיה", "רבים", "הושחתו", "ועצומים", "כל", "הרוגיה", "רבים", "היו", "פצעי", "רוכל", "המרגילים", "לדבר", "ערוה", "כניצוץ", "מבעיר", "גחלת", "(ירמיהו", "ה,", "כז)", "ככלוב", "מלא", "עוף", "כן", "בתיהם", "מלאים", "מרמה", "מנע", "רבים", "מתוך", "ביתך", "ולא", "הכל", "תביא", "ביתך", "רבים", "יהיו", "דורשי", "שלומך", "גלה", "סודך", "לאחד", "מאלף", "משוכבת", "חיקך", "שמור", "פתחי", "פיך", "אל", "תצר", "צרת", "מחר", "(משלי", "כז,", "א)", "כי", "לא", "תדע", "מה", "ילד", "יום", "שמא", "למחר", "איננו", "ונמצא", "מצטער", "על", "עולם", "שאינו", "שלו"]
def paragraph11 : List String := ["(משלי", "טו,", "טו)", "כל", "ימי", "עני", "רעים", "בן", "סירא", "אומר", "אף", "לילות", "בשפל", "גגים", "גגו", "ובמרום", "הרים", "כרמו", "ממטר", "גגים", "לגגו", "ומעפר", "כרמו", "לכרמים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev bad (night extended : Bool) := !night || extended

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «ben-sira» then decide ((words.drop 128).take 2 = ["בן", "סירא"]) else
  false

theorem textualCase (d e : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 27).take 7 = ["אשה", "יפה", "אשרי", "בעלה", "מספר", "ימיו", "כפלים"]) ∧
    (e = 2 * d → d ≤ e ∧ e - d = d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 128).take 5 = ["בן", "סירא", "אומר", "אף", "לילות"]) ∧
    (bad n e = false ↔ n = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.BenSiraGoodSayings
