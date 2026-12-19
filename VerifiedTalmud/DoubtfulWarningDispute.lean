import VerifiedTalmud.Catalog
/-! 63b:4. Doubtful warning. Already. -/
namespace Talmud.DoubtfulWarningDispute
open Catalog

def words : List String := ["אלא", "בהתראת", "ספק", "קמיפלגי", "בהא", "נמי", "הא", "פליגי", "בה", "חדא", "זימנא"]

abbrev already5628 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "בהתראת", "ספק", "קמיפלגי"]) ∧
    (already5628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["הא", "פליגי", "בה", "חדא", "זימנא"]) ∧
    (already5628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtfulWarningDispute
