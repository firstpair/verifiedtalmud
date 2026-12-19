import VerifiedTalmud.Catalog
/-! 89a:1–2. Asked. Not. -/
namespace Talmud.LostGetLostReceipt
open Catalog

def paragraph1 : List String := ["גובה", "כתובתה"]
def paragraph2 : List String := ["כתובה", "ואין", "עמה", "גט", "היא", "אומרת", "אבד", "גיטי", "והוא", "אומר", "אבד", "שוברי", "וכן", "בעל", "חוב", "שהוציא", "שטר", "חוב", "ואין", "עמו", "פרוזבול", "הרי", "אלו", "לא", "יפרעו"]

def words : List String := paragraph1 ++ paragraph2
abbrev paid5309 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 4 = ["כתובה", "ואין", "עמה", "גט"]) ∧
    (paid5309 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["הרי", "אלו", "לא", "יפרעו"]) ∧
    (paid5309 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostGetLostReceipt
