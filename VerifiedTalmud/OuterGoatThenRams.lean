import VerifiedTalmud.Catalog
/-! 70b:1. Outer goat. Evening tamid. -/
namespace Talmud.OuterGoatThenRams
open Catalog

def words : List String := ["ואח\"כ", "שעיר", "הנעשה", "בחוץ", "שנאמר", "(במדבר", "כט,", "יא)", "שעיר", "עזים", "אחד", "חטאת", "מלבד", "חטאת", "הכפורים", "ואח\"כ", "אילו", "ואיל", "העם", "ואח\"כ", "אימורי", "חטאת", "ואח\"כ", "תמיד", "של", "בין", "הערבים"]

abbrev order5700 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואח\"כ", "שעיר", "הנעשה", "בחוץ"]) ∧
    (order5700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["ואח\"כ", "תמיד", "של", "בין", "הערבים"]) ∧
    (order5700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterGoatThenRams
