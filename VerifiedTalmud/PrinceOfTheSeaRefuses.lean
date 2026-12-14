import VerifiedTalmud.Catalog
/-! 74b:9–10. A true flag means he swallows the waters as commanded. In the report of Rav Yehuda in the name of Rav he declines and is struck down. A true flag means the waters cover him. The inference is Rabbi Yitzḥak’s, who is not linked because several sages bear that name. -/
namespace Talmud.PrinceOfTheSeaRefuses
open Catalog

def paragraph9 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "בשעה", "שביקש", "הקב\"ה", "לבראות", "את", "העולם", "אמר", "לו", "לשר", "של", "ים", "פתח", "פיך", "ובלע", "כל", "מימות", "שבעולם", "אמר", "לפניו", "רבש\"ע", "די", "שאעמוד", "בשלי", "מיד", "בעט", "בו", "והרגו", "שנאמר", "(איוב", "כו,", "יב)", "בכחו", "רגע", "הים", "ובתבונתו", "מחץ", "רהב"]
def paragraph10 : List String := ["אמר", "ר'", "יצחק", "ש\"מ", "שרו", "של", "ים", "רהב", "שמו", "ואלמלא", "מים", "מכסין", "אותו", "אין", "כל", "בריה", "יכולה", "לעמוד", "בריחו", "שנאמר", "(ישעיהו", "יא,", "ט)", "לא", "ירעו", "ולא", "ישחיתו", "בכל", "הר", "קדשי", "וגו'", "כמים", "לים", "מכסים", "אל", "תקרי", "לים", "מכסים", "אלא", "לשרה", "של", "ים", "מכסים"]

def words : List String := paragraph9 ++ paragraph10
abbrev struck (swallowed : Bool) := !swallowed
abbrev unbearable (covered : Bool) := !covered

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "בשעה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["פתח", "פיך", "ובלע", "כל", "מימות", "שבעולם"]) ∧
    (struck w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 51).take 10 = ["ואלמלא", "מים", "מכסין", "אותו", "אין", "כל", "בריה", "יכולה", "לעמוד", "בריחו"]) ∧
    (unbearable c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PrinceOfTheSeaRefuses
