import VerifiedTalmud.Catalog
/-! 86a:2–3. Sins lighter than a vain oath; from a vain oath upward repentance suspends and Yom Kippur atones. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Il’ai. For taking His name in vain He does not clear the penitent at once, but He does clear those who transgressed other negative commandments. -/
namespace Talmud.RepentanceBelowVainOath
open Catalog

def paragraph2 : List String := ["ת\"ש", "ר'", "יהודה", "אומר", "כל", "שהוא", "מלא", "תשא", "ולמטה", "תשובה", "מכפרת", "מלא", "תשא", "ולמעלה", "תשובה", "תולה", "ויוה\"כ", "מכפר", "לא", "תשא", "וכל", "דדמי", "ליה"]
def paragraph3 : List String := ["ת\"ש", "לפי", "שנאמר", "בחורב", "תשובה", "ונקה", "יכול", "אף", "לא", "תשא", "עמהן", "ת\"ל", "(שמות", "לד,", "ז)", "לא", "ינקה", "יכול", "אף", "שאר", "חייבי", "לאוין", "כן", "ת\"ל", "את", "שמו", "שמו", "הוא", "דאינו", "מנקה", "אבל", "מנקה", "שאר", "חייבי", "לאוין"]

def words : List String := paragraph2 ++ paragraph3
abbrev repentanceAtones (belowVainOath vainOathItself : Bool) : Bool := belowVainOath && !vainOathItself
abbrev cleared (vainName repented : Bool) : Bool := repented && !vainName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["כל", "שהוא", "מלא", "תשא", "ולמטה", "תשובה", "מכפרת"]) ∧
    (repentanceAtones true false = true ∧ repentanceAtones false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 9 = ["שמו", "הוא", "דאינו", "מנקה", "אבל", "מנקה", "שאר", "חייבי", "לאוין"]) ∧
    (cleared true r = false ∧ cleared false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepentanceBelowVainOath
