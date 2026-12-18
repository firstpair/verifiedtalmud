import VerifiedTalmud.Catalog
/-! 3a:6–7. Yes; the flag says whether he is a minor. A minor from karet. -/
namespace Talmud.MinorImpureButNoKaret
open Catalog

def paragraph6 : List String := ["הכל", "מטמאין", "בטמא", "מת", "לאתויי", "מאי", "לאתויי", "קטן", "סלקא", "דעתך", "אמינא", "(במדבר", "יט,", "כ)", "איש", "אשר", "יטמא", "ולא", "יתחטא", "איש", "אין", "קטן", "לא", "קמ\"ל", "(במדבר", "יט,", "יח)", "ועל", "הנפשות", "אשר", "היו", "שם"]
def paragraph7 : List String := ["אלא", "איש", "למעוטי", "מאי", "למעוטי", "קטן", "מכרת"]

def words : List String := paragraph6 ++ paragraph7
abbrev karet3174 (minor : Bool) : Bool := !minor

theorem textualCase  :
    ((words.drop 0).take 8 = ["הכל", "מטמאין", "בטמא", "מת", "לאתויי", "מאי", "לאתויי", "קטן"]) ∧
    (karet3174 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 7 = ["אלא", "איש", "למעוטי", "מאי", "למעוטי", "קטן", "מכרת"]) ∧
    (karet3174 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorImpureButNoKaret
