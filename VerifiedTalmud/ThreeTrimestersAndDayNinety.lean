import VerifiedTalmud.Catalog
/-! 31a:7–8. Each period is three months. Thirty days a month is the modeling assumption. Day ninety then closes the first period. Abaye answers the objection that the day cannot be known. -/
namespace Talmud.ThreeTrimestersAndDayNinety
open Catalog

def paragraph7 : List String := ["תנו", "רבנן", "שלשה", "חדשים", "הראשונים", "תשמיש", "קשה", "לאשה", "וגם", "קשה", "לולד", "אמצעיים", "קשה", "לאשה", "ויפה", "לולד", "אחרונים", "יפה", "לאשה", "ויפה", "לולד", "שמתוך", "כך", "נמצא", "הולד", "מלובן", "ומזורז"]
def paragraph8 : List String := ["תנא", "המשמש", "מטתו", "ליום", "תשעים", "כאילו", "שופך", "דמים", "מנא", "ידע", "אלא", "אמר", "אביי", "משמש", "והולך", "(תהלים", "קטז,", "ו)", "ושומר", "פתאים", "ה'"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 39).take 1 = ["אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["שלשה", "חדשים", "הראשונים"] ∧
     (words.drop 11).take 1 = ["אמצעיים"] ∧
     (words.drop 16).take 1 = ["אחרונים"]) ∧
    (a = 3 → b = 3 → c = 3 → a + b + c = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 30).take 2 = ["ליום", "תשעים"]) ∧
    (m = 30 → d = 3 * m → d = 90) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeTrimestersAndDayNinety
