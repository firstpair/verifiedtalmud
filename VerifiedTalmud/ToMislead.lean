import VerifiedTalmud.Catalog
/-! 23a:1. Yes. This month is deficient. -/
namespace Talmud.ToMislead
open Catalog

def words : List String := ["למיטעי", "אמרי", "האי", "חסר", "הוא", "והאי", "דלא", "עביד", "מאתמול", "משום", "דלא", "אפשר", "או", "דלמא", "מלא", "הוא", "ובזמנו", "עבדו"]

abbrev mislead3874 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["למיטעי"]) ∧
    (mislead3874 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["אמרי", "האי", "חסר", "הוא"]) ∧
    (mislead3874 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToMislead
