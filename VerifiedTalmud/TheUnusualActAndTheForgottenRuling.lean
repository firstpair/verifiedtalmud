import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:4–5. The account of the sons of Beteira and Hillel begins at 66a:3. Fix the absence of a Torah prohibition and the presence of a rabbinic decree. Hillel says he heard and forgot the ruling. The predicate identifies the question without assigning an answer. -/
namespace Talmud.TheUnusualActAndTheForgottenRuling
open Catalog

def paragraph4 : List String := ["והלא", "מחמר", "מחמר", "כלאחר", "יד", "מחמר", "כלאחר", "יד", "נמי", "נהי", "דאיסורא", "דאורייתא", "ליכא", "איסורא", "מדרבנן", "מיהא", "איכא"]
def paragraph5 : List String := ["היינו", "דקא", "בעי", "מיניה", "דבר", "שיש", "לו", "היתר", "מן", "התורה", "ודבר", "שבות", "עומד", "לפניו", "לעקרו", "כלאחר", "יד", "במקום", "מצוה", "מאי", "אמר", "להן", "הלכה", "זו", "שמעתי", "ושכחתי", "אלא", "הניחו", "להן", "לישראל", "אם", "אין", "נביאים", "הן", "בני", "נביאים", "הן:"]

def words : List String := paragraph4 ++ paragraph5
def context66ap3 : List String := ["גמ׳", "תנו", "רבנן", "הלכה", "זו", "נתעלמה", "מבני", "בתירא", "פעם", "אחת", "חל", "ארבעה", "עשר", "להיות", "בשבת", "שכחו", "ולא", "ידעו", "אם", "פסח", "דוחה", "את", "השבת", "אם", "לאו", "אמרו", "כלום", "יש", "אדם", "שיודע", "אם", "פסח", "דוחה", "את", "השבת", "אם", "לאו", "אמרו", "להם", "אדם", "אחד", "יש", "שעלה", "מבבל", "והלל", "הבבלי", "שמו", "ששימש", "שני", "גדולי", "הדור", "שמעיה", "ואבטליון", "ויודע", "אם", "פסח", "דוחה", "את", "השבת", "אם", "לאו", "שלחו", "וקראו", "לו", "אמרו", "לו", "כלום", "אתה", "יודע", "אם", "הפסח", "דוחה", "את", "השבת", "אם", "לאו", "אמר", "להם", "וכי", "פסח", "אחד", "יש", "לנו", "בשנה", "שדוחה", "את", "השבת", "והלא", "הרבה", "יותר", "ממאתים", "פסחים", "יש", "לנו", "בשנה", "שדוחין", "את", "השבת"]
abbrev pending2083 (torah decree unusual mitzva : Bool) := !torah && decree && unusual && mitzva
def inPassage (p : Person) : Bool :=
  if p = «sons-of-beteira» then decide ((context66ap3.drop 6).take 2 = ["מבני", "בתירא"]) else
  if p = «hillel» then decide ((context66ap3.drop 44).take 2 = ["והלל", "הבבלי"]) else
  false

theorem textualCase (u m : Bool) :
    (inPassage «sons-of-beteira» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 9).take 8 = ["נהי", "דאיסורא", "דאורייתא", "ליכא", "איסורא", "מדרבנן", "מיהא", "איכא"]) ∧
    (pending2083 false true u m = true ↔ u = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

theorem consequence (t d : Bool) :
    (inPassage «sons-of-beteira» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 32).take 5 = ["כלאחר", "יד", "במקום", "מצוה", "מאי"] ∧
     (words.drop 39).take 4 = ["הלכה", "זו", "שמעתי", "ושכחתי"]) ∧
    (pending2083 t d true true = true ↔ t = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.TheUnusualActAndTheForgottenRuling
