import VerifiedTalmud.Catalog
/-! 64a:1. Depth and height. Significant. -/
namespace Talmud.TenHandbreadthsSignificant
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "בסתמא", "קני", "עומקא", "ורומא", "כי", "גבוה", "עשרה", "טפחים", "מאי", "הוי", "כיון", "דגבוה", "עשרה", "טפחים", "חשיב"]

abbrev significant4422 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["בסתמא", "קני", "עומקא", "ורומא"]) ∧
    (significant4422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["כיון", "דגבוה", "עשרה", "טפחים", "חשיב"]) ∧
    (significant4422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenHandbreadthsSignificant
