import VerifiedTalmud.Catalog
/-! 76a:5–6. Doubled. Do not teach. -/
namespace Talmud.DoubledCondition
open Catalog

def paragraph5 : List String := ["איכא", "דאמרי", "לר'", "מאיר", "קאמר", "ליה", "ואיכא", "דאמרי", "לרבנן", "קאמר", "להו", "איכא", "דאמרי", "לר'", "מאיר", "קאמר", "ליה", "והכי", "קאמר", "ליה", "אין", "לך", "תנאי", "בכתובים", "שאינו", "כפול", "והוו", "להו", "שני", "כתובים", "הבאין", "כאחד", "וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph6 : List String := ["איכא", "דאמרי", "לרבנן", "קאמר", "להו", "והכי", "קאמר", "להו", "אין", "לך", "תנאי", "בכתובים", "שאינו", "כפול", "וגמרינן", "מינייהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev doubled5243 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["לר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 6 = ["אין", "לך", "תנאי", "בכתובים", "שאינו", "כפול"]) ∧
    (doubled5243 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 7 = ["וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (doubled5243 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubledCondition
