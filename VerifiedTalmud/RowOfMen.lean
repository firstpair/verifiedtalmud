import VerifiedTalmud.Catalog
/-! 11a:1. The flag says whether a row of men relays the report. It remains unchanged. -/
namespace Talmud.RowOfMen
open Catalog

def words : List String := ["כגון", "דקיימי", "דרא", "דגברי", "ואמרי", "כדקאי", "קאי"]

abbrev known2742 (row : Bool) : Bool := row

theorem textualCase  :
    ((words.drop 0).take 4 = ["כגון", "דקיימי", "דרא", "דגברי"]) ∧
    (known2742 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["ואמרי", "כדקאי", "קאי"]) ∧
    (known2742 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RowOfMen
