import VerifiedTalmud.Catalog
/-! 89a:9–10. Because of leaning; the flag says whether women bring it. No leaning. -/
namespace Talmud.LeaningForMenNotWomen
open Catalog

def paragraph9 : List String := ["אלא", "משום", "סמיכה", "דאילו", "פסח", "לא", "בעי", "סמיכה", "ואילו", "מותר", "בעי", "סמיכה"]
def paragraph10 : List String := ["הא", "תינח", "קרבן", "אנשים", "קרבן", "נשים", "מאי", "איכא", "למימר"]

def words : List String := paragraph9 ++ paragraph10
abbrev leaning3484 (women : Bool) : Bool := !women

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "משום", "סמיכה"]) ∧
    (leaning3484 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["הא", "תינח", "קרבן", "אנשים", "קרבן", "נשים", "מאי", "איכא", "למימר"]) ∧
    (leaning3484 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeaningForMenNotWomen
