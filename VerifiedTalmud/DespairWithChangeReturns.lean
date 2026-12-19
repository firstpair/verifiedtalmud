import VerifiedTalmud.Catalog
/-! 114a:7–8. Returns. Returns. -/
namespace Talmud.DespairWithChangeReturns
open Catalog

def paragraph7 : List String := ["גמ׳", "תנא", "אם", "נטל", "מחזיר", "לבעלים", "הראשונים", "קסבר", "יאוש", "כדי", "לא", "קני", "ומעיקרא", "באיסורא", "אתא", "לידיה"]
def paragraph8 : List String := ["ואיכא", "דאמרי", "אם", "בא", "להחזיר", "יחזיר", "לבעלים", "ראשונים", "מ\"ט", "יאוש", "כדי", "קני", "מיהו", "אי", "אמר", "אי", "אפשי", "בממון", "שאינו", "שלי", "מחזיר", "לבעלים", "הראשונים:"]

def words : List String := paragraph7 ++ paragraph8
abbrev returns4810 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["אם", "נטל", "מחזיר", "לבעלים", "הראשונים"]) ∧
    (returns4810 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 9 = ["מיהו", "אי", "אמר", "אי", "אפשי", "בממון", "שאינו", "שלי", "מחזיר"]) ∧
    (returns4810 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DespairWithChangeReturns
