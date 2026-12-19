import VerifiedTalmud.Catalog
/-! 18a:6–7. The flag says whether reassigned. For blemished offspring. -/
namespace Talmud.AsItIs
open Catalog

def paragraph6 : List String := ["ניתק", "אין", "לא", "ניתק", "לא", "מ\"ט", "(ויקרא", "ה,", "יט)", "הוא", "בהווייתו", "יהא"]
def paragraph7 : List String := ["ולהאי", "תנא", "דקא", "יליף", "מהני", "קראי", "תיפוק", "לי", "(ויקרא", "ג,", "א)", "מזכר", "ונקבה", "ההוא", "מיבעי", "ליה", "לולד", "בעלי", "מומין", "ולתמורת", "בעלי", "מומין"]

def words : List String := paragraph6 ++ paragraph7
abbrev transferred3856 (reassigned : Bool) : Bool := reassigned

theorem textualCase  :
    ((words.drop 0).take 5 = ["ניתק", "אין", "לא", "ניתק", "לא"]) ∧
    (transferred3856 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["ההוא", "מיבעי", "ליה", "לולד", "בעלי", "מומין"]) ∧
    (transferred3856 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsItIs
