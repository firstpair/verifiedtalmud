import VerifiedTalmud.Catalog
/-! 24a:1–2. The flag says whether it is a sacred item. Only the sacred are burned. -/
namespace Talmud.BurnedOnlyInTheSacredPlace
open Catalog

def paragraph1 : List String := ["ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]
def paragraph2 : List String := ["אי", "מה", "כאן", "בשריפה", "אף", "כל", "איסורין", "שבתורה", "בשריפה", "אמר", "קרא", "(ויקרא", "ו,", "כג)", "בקדש", "באש", "תשרף", "בקדש", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]

def words : List String := paragraph1 ++ paragraph2
abbrev burned3188 (sacred : Bool) : Bool := sacred

theorem textualCase  :
    ((words.drop 0).take 8 = ["ואם", "אינו", "ענין", "לאכילה", "תנהו", "ענין", "לאיסור", "הנאה"]) ∧
    (burned3188 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["בקדש", "בשריפה", "ואין", "כל", "איסורין", "שבתורה", "בשריפה"]) ∧
    (burned3188 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedOnlyInTheSacredPlace
