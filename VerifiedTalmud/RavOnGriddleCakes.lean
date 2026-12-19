import VerifiedTalmud.Catalog
/-! 8a:14. Asked. From griddle cakes. -/
namespace Talmud.RavOnGriddleCakes
open Catalog

def words : List String := ["ורב", "בחביתין", "כמאן", "ס\"ל", "אי", "כר'", "אלעזר", "לילף", "מחביתין"]

abbrev asked4630 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ורב", "בחביתין", "כמאן", "ס\"ל"]) ∧
    (asked4630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["לילף", "מחביתין"]) ∧
    (asked4630 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavOnGriddleCakes
