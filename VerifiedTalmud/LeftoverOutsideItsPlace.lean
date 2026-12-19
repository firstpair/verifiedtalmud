import VerifiedTalmud.Catalog
/-! 28b:1–4. Outside place. From karet. -/
namespace Talmud.LeftoverOutsideItsPlace
open Catalog

def paragraph1 : List String := ["אם", "אינו", "ענין", "לחוץ", "לזמנו", "תנהו", "לענין", "חוץ", "למקומו", "ומיעט", "רחמנא", "גבי", "נותר", "(ויקרא", "יט,", "ח)", "ואוכליו", "עונו", "ישא", "למעוטי", "חוץ", "למקומו"]
def paragraph2 : List String := ["ואימא", "ואוכליו", "עונו", "ישא", "זהו", "חוץ", "למקומו", "ולמעוטי", "נותר", "מכרת"]
def paragraph3 : List String := ["מסתברא", "נותר", "הוה", "ליה", "לאוקמי", "בכרת", "למגמר", "עון", "עון", "לחוץ", "לזמנו", "דדמי", "ליה", "בז\"ב"]
def paragraph4 : List String := ["אדרבה", "חוץ", "למקומו", "הוה", "ליה", "לאוקמי", "בכרת", "למגמר", "עון", "עון", "לחוץ", "לזמנו", "דדמי", "ליה", "במקד\"ש"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev karet5477 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 4 = ["תנהו", "לענין", "חוץ", "למקומו"]) ∧
    (karet5477 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["למעוטי", "חוץ", "למקומו"]) ∧
    (karet5477 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftoverOutsideItsPlace
