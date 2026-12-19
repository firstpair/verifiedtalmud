import VerifiedTalmud.Catalog
/-! 14a:1. Forgiven. Not definite. -/
namespace Talmud.RepentanceAndKaret
open Catalog

def words : List String := ["כדאמרינן", "מעיקרא", "שאם", "עשו", "תשובה", "ב\"ד", "של", "מעלה", "מוחלין", "להן", "מאי", "אמרת", "הא", "לא", "עבוד", "תשובה", "לא", "פסיקא", "מילתא", "לכרת"]

abbrev definite4017 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 8 = ["שאם", "עשו", "תשובה", "ב\"ד", "של", "מעלה", "מוחלין", "להן"]) ∧
    (definite4017 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["לא", "פסיקא", "מילתא", "לכרת"]) ∧
    (definite4017 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RepentanceAndKaret
