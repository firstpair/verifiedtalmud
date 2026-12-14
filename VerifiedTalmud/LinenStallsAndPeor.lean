import VerifiedTalmud.Catalog
/-! 106a:9–11. Take a fair price of ten and a discount of one. She asks for the worship of Peor and also for denial of the Torah of Moses. -/
namespace Talmud.LinenStallsAndPeor
open Catalog

def paragraph9 : List String := ["עשה", "להן", "קלעים", "מהר", "שלג", "עד", "בית", "הישימות", "והושיב", "בהן", "זונות", "זקינה", "מבחוץ", "וילדה", "מבפנים", "ובשעה", "שישראל", "אוכלין", "ושותין", "ושמחין", "ויוצאין", "לטייל", "בשוק", "אומרת", "לו", "הזקינה", "אי", "אתה", "מבקש", "כלי", "פשתן", "זקינה", "אומרת", "לו", "בשוה", "וילדה", "אומרת", "לו", "בפחות", "שתים", "ושלש", "פעמים"]
def paragraph10 : List String := ["ואח\"כ", "אומרת", "לו", "הרי", "את", "כבן", "בית", "שב", "ברור", "לעצמך", "וצרצורי", "של", "יין", "עמוני", "מונח", "אצלה", "ועדיין", "לא", "נאסר", "(יין", "של", "עמוני", "ולא)", "יין", "של", "נכרים", "אמרה", "לו", "רצונך", "שתשתה", "כוס", "של", "יין", "כיון", "ששתה", "בער", "בו"]
def paragraph11 : List String := ["אמר", "לה", "השמיעי", "לי", "הוציאה", "יראתה", "מתוך", "חיקה", "אמרה", "לו", "עבוד", "לזה", "אמר", "לה", "הלא", "יהודי", "אני", "אמרה", "לו", "ומה", "איכפת", "לך", "כלום", "מבקשים", "ממך", "אלא", "פיעור", "[והוא", "אינו", "יודע", "שעבודתה", "בכך]", "ולא", "עוד", "אלא", "שאיני", "מנחתך", "עד", "שתכפור", "בתורת", "משה", "רבך", "שנא'", "(הושע", "ט,", "י)", "המה", "באו", "בעל", "פעור", "וינזרו", "לבשת", "ויהיו", "שקוצים", "באהבם"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev price (fair discount : Nat) (young : Bool) : Nat := if young then fair - discount else fair
abbrev released (worshipped deniedTorah : Bool) := worshipped && deniedTorah

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 119).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 31).take 8 = ["זקינה", "אומרת", "לו", "בשוה", "וילדה", "אומרת", "לו", "בפחות"]) ∧
    (price 10 1 false = 10 ∧ price 10 1 true < price 10 1 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w d : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 116).take 5 = ["עד", "שתכפור", "בתורת", "משה", "רבך"]) ∧
    (released w d = true ↔ w = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.LinenStallsAndPeor
