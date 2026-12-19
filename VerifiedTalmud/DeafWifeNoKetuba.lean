import VerifiedTalmud.Catalog
/-! 113a:5. The flag says whether deaf; none. Would refrain. -/
namespace Talmud.DeafWifeNoKetuba
open Catalog

def words : List String := ["ומאי", "שנא", "קטנה", "דאית", "לה", "כתובה", "ומאי", "שנא", "חרשת", "דלית", "לה", "כתובה", "דא\"כ", "מימנעי", "ולא", "נסבי", "לה"]

abbrev ketuba5122 (deaf : Bool) : Bool := !deaf

theorem textualCase  :
    ((words.drop 6).take 6 = ["ומאי", "שנא", "חרשת", "דלית", "לה", "כתובה"]) ∧
    (ketuba5122 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["מימנעי", "ולא", "נסבי", "לה"]) ∧
    (ketuba5122 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafWifeNoKetuba
