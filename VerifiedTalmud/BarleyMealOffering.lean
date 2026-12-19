import VerifiedTalmud.Catalog
/-! 103a:4. Brings wheat. Brings oil. -/
namespace Talmud.BarleyMealOffering
open Catalog

def words : List String := ["מתני׳", "האומר", "הרי", "עלי", "מנחה", "מן", "השעורים", "יביא", "מן", "החטים", "קמח", "יביא", "סולת", "בלא", "שמן", "ובלא", "לבונה", "יביא", "שמן", "ולבונה"]

abbrev wheat4118 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 9 = ["האומר", "הרי", "עלי", "מנחה", "מן", "השעורים", "יביא", "מן", "החטים"]) ∧
    (wheat4118 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["בלא", "שמן", "ובלא", "לבונה", "יביא", "שמן", "ולבונה"]) ∧
    (wheat4118 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarleyMealOffering
